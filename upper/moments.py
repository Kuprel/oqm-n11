"""Exact local check of the small first moment case of the N11 upper bound.

Uses the polygon weights in Sebastian Pokutta's dyadic-rotation archive.
The sign search, cosine brackets and Legendre bounds below are local.
Run from upper/ with Python 3.9 or newer. See MOMENTS.md.
"""

import hashlib
import json
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path

from filters import C

DIGEST = "e48c2231cf67a9ea74d067829f403c5c0350e7b64e23aee9957eba8d10bd2cfd"
UNIT = 10**8
SCALE = 2**90
LAST = 4095
POPCOUNT = [bin(i).count("1") for i in range(4096)]


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def rotate(word, n, offset):
    """Translate an antiperiodic sign word, int bit zero meaning minus."""
    mask = (1 << n) - 1
    k = offset % (2 * n)
    full = word | ((mask ^ word) << n)
    return ((full | (full << (2 * n))) >> k) & mask


def autocorrelation(n, weights, word):
    mask = (1 << n) - 1
    extended = word | ((mask ^ word) << n)
    total = 0
    for k, w in weights:
        diff = (word ^ (extended >> k)) & mask
        total += w * (n - 2 * (POPCOUNT[diff & 4095] + POPCOUNT[diff >> 12]))
    return total


def coefficients(n, cross, offset, word):
    """Integer coefficients of the second string with the first one fixed."""
    linear = [0] * n
    for k, w in cross:
        # Reindex sum a_i b_(i+k) as sum a_(i-k) b_i.
        for lag in (-k, k + offset):
            bits = rotate(word, n, lag)
            for j in range(n):
                linear[j] += w if (bits >> j) & 1 else -w
    return linear


def maximum(key, weights):
    kind, n = key[0], int(key[1:])
    cut = (n - 1) // 2
    single = kind == "s"
    offset = int(kind == "d")
    check(kind in ("s", "b", "d") and 3 <= n <= (22 if single else 13), "polygon")
    check(len(weights) == cut + (0 if single else (n + 1 - offset) // 2), "lag count")
    auto = [(k, w) for k, w in enumerate(weights[:cut], 1) if w]
    size = 1 << n
    if single:
        # Simultaneous complementation preserves every autocorrelation.
        return F(max(autocorrelation(n, auto, x) for x in range(size // 2)), n * UNIT)
    cross = [(k, w) for k, w in enumerate(weights[cut:]) if w]
    energy = [autocorrelation(n, auto, x) for x in range(size)]
    answer = None
    for a in range(size // 2):
        if any(rotate(a, n, k) < a for k in range(1, 2 * n)):
            continue
        linear = coefficients(n, cross, offset, a)
        # All sums over subsets, including the empty and full subsets.
        scores = [energy[a] - sum(linear)]
        for c in linear:
            scores.extend([v + 2 * c for v in scores])
        value = max(v + e for v, e in zip(scores, energy))
        answer = value if answer is None else max(answer, value)
    return F(answer, 2 * n * UNIT)


def larger(a, q):
    """Number of zeros of U_(q-1) strictly to the right of a/SCALE."""
    prev, cur, sign, count = 0, 1, 1, 0
    for _ in range(q - 1):
        prev, cur = cur, 2 * a * cur - SCALE**2 * prev
        if cur * sign < 0:
            sign = -sign
            count += 1
    return count


def cosine(t):
    check(0 < t < F(1, 2), "need a positive nontrivial cosine")
    j, q = t.numerator, t.denominator
    lo, hi = 0, SCALE
    while hi > lo + 1:
        a = (hi + lo) // 2
        if larger(a, q) >= j:
            lo = a
        else:
            hi = a
    check(larger(lo, q) == j and larger(hi, q) == j - 1, "cosine bracket")
    return lo


def error(n):
    return 3 * n * (n + 1) // 2


def modes(t):
    """Integer approximations at all odd degrees, plus a uniform tail bound."""
    a = cosine(t)
    p, r = SCALE, a
    odd = [r]
    for n in range(2, LAST + 1):
        p, r = r, ((2 * n - 1) * a * r - (n - 1) * SCALE * p) // (n * SCALE)
        if n % 2:
            odd.append(r)
    # Bound (P_(N-1) - x P_N)^2/(1-x^2) + P_N^2 by endpoint errors.
    u = abs(r) + error(LAST)
    s = abs(SCALE * p - a * r) + SCALE * (error(LAST - 1) + error(LAST) + 1)
    d = SCALE**2 - (a + 1) ** 2
    check(d > 0, "singular Legendre estimate")
    bound = 1 + isqrt(u**2 + s**2 // d)
    check((bound**2 - u**2) * d >= s**2, "envelope")
    return odd, bound


def evaluate(data, verbose=False):
    base = data["BASE"]
    cap = F(base, UNIT)
    # Combine equal angular nodes before enclosing any Legendre value.
    weights = [{F(0): base}, {F(0): base}]
    for key, row in data["LAGS"].items():
        price = maximum(key, row)
        cap += price
        if verbose:
            print(key, price, flush=True)
        n = int(key[1:])
        cut = (n - 1) // 2
        offset = int(key[0] == "d")
        for i, w in enumerate(row):
            if w == 0:
                continue
            t = F(i + 1, n) if i < cut else F(2 * (i - cut) + offset, 2 * n)
            for j, coeff in enumerate(weights):
                coeff[t] = coeff.get(t, 0) + (-w if j and i >= cut else w)
    check(cap == F(441748986381, 800800000000), "polygon maxima")
    nodes = {t: modes(t) for t in set(weights[0]) | set(weights[1]) if t}
    low = []
    for coeff in weights:
        tail = coeff[0] * SCALE - sum(abs(coeff[t]) * nodes[t][1] for t in nodes)
        check(tail >= 0, "far polygon tail")
        row = [coeff[0] * SCALE] * ((LAST + 1) // 2)
        for t, (values, _) in nodes.items():
            w = coeff[t]
            for k, x in enumerate(values):
                row[k] += w * x - abs(w) * error(2 * k + 1)
        check(min(row[11:]) >= 0, "near polygon tail")
        low.append([F(x, UNIT * SCALE) for x in row[:11]])
        if verbose:
            print("Lower far-tail weight", tail, "/", UNIT * SCALE)
    return cap, low


def upper(cap, low, alpha):
    targets = [alpha * F(c, 10**15) for c in C]
    plus, minus = low
    eps = max(
        [F(0)]
        + [v - b for v, b in zip(targets, plus[1:])]
        + [-v - b for v, b in zip(targets, minus[1:])]
    )
    factor = 1 - plus[0] - eps
    check(minus[0] >= -1 and factor >= 0, "first moment coefficients")
    return cap + eps + factor * F(584, 1000) ** 2


@lru_cache(None)
def run(verbose=False):
    raw = Path(__file__).with_name("polygon_weights.json").read_bytes()
    check(hashlib.sha256(raw).hexdigest() == DIGEST, "polygon data")
    price, low = evaluate(json.loads(raw), verbose)
    reference = upper(price, low, F(999937, 10**6))
    direct = upper(price, low, F(999931, 10**6))
    check(reference < F(".691273") and direct < F(".691279"), "small first moments")
    if verbose:
        print("Polygon sum including offset", price)
        print("Small moment at 0.999937 <=", reference)
        print("Small moment at 0.999931 <=", direct)
        print(
            "Upper bounds rounded up to 12 places",
            *(-(-b * 10**12 // 1) for b in (reference, direct)),
        )
    return reference, direct


if __name__ == "__main__":
    run(True)
