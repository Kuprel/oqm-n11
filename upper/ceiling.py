"""Numerical estimate of the best upper bound from functionals of low degree. See CEILING.md. Not a proof.

U(L) is the minimum over lam_1 = 1, |lam_n| <= 1 (odd n <= L) of the largest value of
sum_n lam_n c_n(f, g) over all odd sign patterns on 1024 x 2048 cells of the sphere.
Needs torch, numpy and scipy. Usage: python3 upper/ceiling.py L [seconds] [device]
"""

import json
import math
from pathlib import Path
import sys
import time

import numpy as np
from scipy.optimize import linprog
import torch

ROOT = Path(__file__).resolve().parent
N, H = 2048, 512  # longitude sectors, height bands on the northern half


def table(L, dev):
    """For each order m, the integrals of sqrt(2n+1) A_{n,m} over the bands, for odd n (paper, (6) and (7))."""
    t = torch.arange(H, device=dev, dtype=torch.float64) / H
    q = torch.sqrt(1 - t * t)
    a = torch.zeros(L + 3, H, device=dev, dtype=torch.float64)
    a[0] = 1
    U = torch.zeros(L + 1, H, device=dev, dtype=torch.float64)
    base, diag = math.pi / 2 - torch.asin(t), 1.0
    out = torch.zeros(L + 1, (L + 1) // 2, H, device=dev, dtype=torch.float64)
    for n in range(1, L + 1):
        m = torch.arange(n + 1, device=dev, dtype=torch.float64)
        diag *= (2 * n - 1) / (2 * n)
        x = torch.sqrt(n * n - m * m) / n
        y = torch.sqrt((n + m) * (n + m - 1)) / (2 * n)
        z = torch.sqrt(torch.clamp((n - m) * (n - m - 1), min=0)) / (2 * n)
        left = torch.cat([-a[1:2], a[:n]])
        new = t * (x[:, None] * a[: n + 1]) + q * (z[:, None] * a[1 : n + 2] - y[:, None] * left)
        if n % 2:
            base = (n * base - t * q**n) / (n + 1)
            m = m[:n]
            d = (n + 1.0) ** 2 * (n * n - m * m)
            b = (2 * n - 1) / torch.sqrt(d)
            c = (n - 2) * torch.sqrt(torch.clamp((n - 1.0) ** 2 - m * m, min=0) / d)
            U[:n] = b[:, None] * (q * q * a[:n]) + c[:, None] * U[:n]
            U[n] = -math.sqrt(diag) * base
            band = U[: n + 1].clone()
            band[:, :-1] -= U[: n + 1, 1:]
            out[: n + 1, n // 2] = band * math.sqrt(2 * n + 1)
        a = torch.zeros_like(a)
        a[: n + 1] = new
    return out


class Patterns:
    def __init__(self, L, dev):
        self.D, self.L, self.dev = (L + 1) // 2, L, dev
        self.T = table(L, dev).float()
        m = torch.arange(L + 1, device=dev, dtype=torch.float64) * math.pi / N
        self.sinc = torch.sinc(m / math.pi).float()
        self.mult = torch.where(m > 0, 2.0, 1.0).float()

    def coeff(self, f):
        F = torch.fft.fft(f, dim=-1)[..., : self.L + 1] / N * self.sinc
        F = torch.view_as_real(F).permute(2, 1, 3, 0)  # order, band, re/im, batch
        return torch.bmm(self.T, F.reshape(self.L + 1, H, -1).contiguous())

    def products(self, a, b):
        p = (a.double() * b.double()).reshape(self.L + 1, self.D, 2, -1).sum(2)
        return torch.einsum("m,mnb->bn", self.mult.double(), p)

    def field(self, a, lam):
        """Cell weights W with sum(f W) = sum_n lam_n c_n(f, g), where a = coeff(g)."""
        lam = lam.float().expand(a.shape[-1] // 2, self.D).T.repeat(1, 2)
        x = torch.bmm(self.T.transpose(1, 2), a * lam[None]).reshape(self.L + 1, H, 2, -1)
        G = torch.zeros(x.shape[-1], N, H, device=self.dev, dtype=torch.complex64)
        G[:, : self.L + 1] = torch.complex(x[:, :, 0], x[:, :, 1]).permute(2, 0, 1) * (self.sinc * self.mult)[:, None]
        return torch.fft.ifft(G, dim=1).real.transpose(-1, -2)

    def climb(self, g, lam, steps):
        """Alternating best responses. The score never decreases."""
        for _ in range(steps):
            f = torch.where(self.field(self.coeff(g), lam) >= 0, 1.0, -1.0)
            w = self.field(self.coeff(f), lam)
            g, score = torch.where(w >= 0, 1.0, -1.0), w.abs().sum((-1, -2)).double()
        return f, g, score

    def random(self, count):
        """Signs of random harmonic fields with various spectra."""
        a = self.coeff(torch.sign(torch.randn(count, H, N, device=self.dev)))
        decay = torch.randint(0, 4, (count, 1), device=self.dev).double()
        n = 2 * torch.arange(self.D, device=self.dev, dtype=torch.float64) + 1
        return torch.where(self.field(a, n ** (-decay)) >= 0, 1.0, -1.0)


def master(C):
    """Best mixture of the given columns, and the functional that prices them."""
    K, D = C.shape
    cost = np.r_[-C[:, 0], np.ones(2 * D - 2)]
    A = np.block([[C[:, 1:].T, -np.eye(D - 1), np.eye(D - 1)], [np.ones((1, K)), np.zeros((1, 2 * D - 2))]])
    q = linprog(cost, A_eq=A, b_eq=np.r_[np.zeros(D - 1), 1], method="highs")
    lam = np.r_[1, q.eqlin.marginals[:-1]]
    if abs((C @ lam).max() + q.fun) > 1e-6 or abs(lam).max() > 1 + 1e-9:
        raise ArithmeticError("linear programming duality failed")
    return -q.fun, lam


def stored(dev):
    data = json.loads((ROOT.parent / "dense/signs.json").read_bytes())
    k = torch.tensor([data["f"], data["g"]])
    k = torch.cat([k, -k], -1)
    return torch.where(torch.arange(H)[:, None] >= k[:, :, None], 1.0, -1.0)


def optimize(L, seconds, dev):
    P, start = Patterns(L, dev), time.time()
    first = stored(dev)
    C, G = [], []
    for i in range(0, first.shape[1], 48):
        f, g = first[0, i : i + 48].to(dev), first[1, i : i + 48].to(dev)
        C.append(P.products(P.coeff(f), P.coeff(g)))
        G.append((g > 0).cpu())
    C, G, step = torch.cat(C), torch.cat(G), 0
    value, lam = master(C.cpu().numpy())
    while time.time() - start < seconds:
        lt = torch.tensor(lam, device=dev)
        top = (C @ lt).topk(32).indices.cpu()
        g = torch.cat([G[top].to(dev).float() * 2 - 1, P.random(32)])
        f, g, score = P.climb(g, lt, 25 if step % 4 == 0 else 6)
        good = score > value + 1e-9
        C = torch.cat([C, P.products(P.coeff(f), P.coeff(g))[good]])
        G = torch.cat([G, (g[good] > 0).cpu()])
        if len(C) > 2500:
            keep = (C @ lt).topk(1200).indices
            C, G = C[keep], G[keep.cpu()]
        value, lam = master(C.cpu().numpy())
        step += 1
    return P, value, lam


def stress(P, lam, seconds):
    """Largest score reached from fresh random starts."""
    lt, start, scores = torch.tensor(lam, device=P.dev), time.time(), []
    while time.time() - start < seconds:
        scores.append(P.climb(P.random(64), lt, 80)[2].cpu())
    return torch.cat(scores)


if __name__ == "__main__":
    L = int(sys.argv[1])
    seconds = float(sys.argv[2]) if len(sys.argv) > 2 else 60
    dev = sys.argv[3] if len(sys.argv) > 3 else ("cuda" if torch.cuda.is_available() else "cpu")
    if L % 2 == 0 or not 3 <= L <= 63:
        raise SystemExit("L must be odd, from 3 to 63")
    torch.manual_seed(0)
    P, value, lam = optimize(L, seconds, dev)
    lam = np.round(lam, 9)
    s = stress(P, lam, seconds / 2)
    print(f"L={L} mixture value {value:.7f}, best score against the functional {float(s.max()):.7f}")
    print(f"{len(s)} random starts, share within 1e-5 of the best {float((s > s.max() - 1e-5).double().mean()):.3f}")
    print("functional", json.dumps(lam.tolist()))
