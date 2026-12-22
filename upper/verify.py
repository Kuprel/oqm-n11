"""Conditional upper bound for N11. Run with Python 3.9 or later.

This verifies the angular step, using the two published sign estimates in
README.md as hypotheses. No search code or precomputed angular bounds enter.
"""

from fractions import Fraction as F
from math import sqrt
from pathlib import Path
import json
import hashlib

from filters import Q, DEG, CUT, UNIT, prepare
from triangle import certify, hemisphere

G = F(".692350000006")
REFERENCE = F(".999937")
OMEGA = 75025  # numerator over 100000
DEPTH = 20
ERROR = 1 + DEG * DEPTH


def bisect(row):
    left, right = [], []
    while row:
        left.append(row[0])
        right.append(row[-1])
        row = [(a + b) // 2 for a, b in zip(row, row[1:])]
    return left, right[::-1]


def pieces(rows, inside, resolution, depth=0, index=0):
    # Integer coordinates for the left and right endpoints, in units 1/den.
    den = UNIT << depth
    base = CUT << depth if inside else 0
    width = UNIT - CUT if inside else CUT
    lo = base + index * width
    hi = lo + width
    if not 0 <= lo < hi <= den or depth > DEPTH:
        raise ArithmeticError("invalid interval")
    if (inside and depth >= 6) or (
        not inside and (width * resolution) ** 2 <= den * (den - hi)
    ):
        yield lo, width, den, rows
    else:
        halves = [bisect(v) for v in rows]
        for j in range(2):
            yield from pieces(
                [pair[j] for pair in halves],
                inside,
                resolution,
                depth + 1,
                2 * index + j,
            )


def transverse(lo, width, den, i):
    """Mean of 1 - xi^2 for normalized Bernstein weight i."""
    n = DEG
    v = (n + 2) * (n + 3)
    num = (
        v * (den * den - lo * lo)
        - 2 * lo * width * (i + 1) * (n + 3)
        - width**2 * (i + 1) * (i + 2)
    )
    div = v * den * den
    if not 0 <= num <= div:
        raise ArithmeticError("invalid transverse moment")
    return num, div


def proposer(s, nu, eta):
    """Use floats to pick feasible integers. No part of the bound depends
    on the accuracy of the proposals or optimality of the choices.
    """
    m = s / Q
    p = [float(hemisphere(i)) for i in range(3, 22, 2)]
    z = sum(a * (v / Q) ** 2 for a, v in zip(p, eta))
    t = sum(a * (u / Q) * (v / Q) for a, u, v in zip(p, nu, eta)) / z
    var = sum(a * (u / Q - t * v / Q) ** 2 for a, u, v in zip(p, nu, eta))
    omega = OMEGA / 100000

    def propose(inside, k, x, y, q):
        k, x = k / Q, x / Q
        y2 = q * (y / Q) ** 2
        if inside:
            a = 0.5 * sqrt(omega / max(1.0e-48, 0.75 * (x * x + y2)))
            return 0, max(1, round(a * Q)), None
        base = var * k * k
        middle = t * k

        def prices(d):
            h, j = m * d - x, d - middle
            low = 0.75 * (h * h + y2)
            high = base + z * j * j
            if (1 - omega) * low > omega * high:
                a = 0.5 * sqrt(omega / max(1.0e-48, low))
                b = 0.5 * sqrt((1 - omega) / max(1.0e-48, high))
            else:
                a = b = 0.5 / sqrt(max(low + high, 1.0e-48))
            return a, b, 2 * (0.75 * a * m * h + b * z * j)

        _, _, slope = prices(-k)
        d = -k
        target = 0.6923553
        if abs(slope) > target:
            sign = 1 if slope < 0 else -1
            left, right = 0.0, abs(k) + abs(x) / m + abs(middle)
            for _ in range(37):
                mid = 0.5 * (left + right)
                if sign * prices(-k + sign * mid)[2] < -target:
                    left = mid
                else:
                    right = mid
            d += sign * left
        a, b, _ = prices(d)
        A = max(1, round(a * Q))
        return round(d * Q), A, max(A, round(b * Q))

    return propose


def up(n, d):
    return -((-n) // d)


def angular(data, resolution):
    cap, outside, s, nu, eta = prepare(data)
    propose = proposer(s, nu, eta)
    masses = []
    beta = [F(0)] * 11
    constant = F(0)
    for inside, rows in ((True, cap), (False, outside)):
        area = mass = F(0)
        count = 0
        for lo, width, den, block in pieces(rows, inside, resolution):
            if len(block) != 3 or any(len(v) != DEG + 1 for v in block):
                raise ArithmeticError("wrong coefficient count")
            count += 1
            weight = cost = 0
            coeff = [0] * 11
            for i, (k, x, y) in enumerate(zip(*block)):
                q, div = transverse(lo, width, den, i)
                d, A, B = propose(inside, k, x, y, q / div)
                if type(d) is not int or type(A) is not int or A <= 0:
                    raise ArithmeticError("invalid proposal")
                weight += abs(k + d) + ERROR
                cost += up(OMEGA * Q**2, 400000 * A)
                if inside:
                    if d or B is not None:
                        raise ArithmeticError("invalid cap proposal")
                    ax = abs(x) + ERROR
                else:
                    if type(B) is not int or B < A:
                        raise ArithmeticError("invalid higher-degree price")
                    cost += up((100000 - OMEGA) * Q**2, 400000 * B)
                    ax = ERROR + up(abs(x * Q - s * d) + abs(d), Q)
                    for j, (u, v) in enumerate(zip(nu, eta), 1):
                        # Product error accounts for both rounded inputs and
                        # their cross term. All error amounts are in Q units.
                        err = abs(k) + abs(d) + ERROR * (abs(u) + 1)
                        h = up(abs(u * k - v * d) + err, Q)
                        coeff[j] += up(B * h * h, Q**2)
                norm = ax * ax + up((abs(y) + ERROR) ** 2 * q, div)
                coeff[0] += up(A * norm, Q**2)
            area += F(width, den)
            scale = F(width, den * (DEG + 1) * Q)
            mass += scale * weight
            constant += scale * cost
            for j in range(len(beta)):
                beta[j] += scale * coeff[j]
        if area != F(UNIT - CUT if inside else CUT, UNIT):
            raise ArithmeticError("incomplete axis partition")
        print("cap" if inside else "outside", count, "intervals")
        masses.append(mass)
    return masses[0], masses[1], constant, beta


UPPER = F(".69235534478")
KG = F("1.4443450282")
DIGEST = "fc20775d6f28768781361ff187a09e432d1b094acae2a9df8ed44a15a2d90a71"


def finish(alpha, a, b, constant, beta):
    if not (a >= 0 and 0 <= b < 1) or any(v < 0 for v in beta):
        raise ArithmeticError("invalid comparison weights")
    extra, _, floor = certify(beta)
    # The score changes by at most |alpha - REFERENCE| by Cauchy-Schwarz.
    small = F(".691273") + abs(alpha - REFERENCE)
    limits = [
        F(x)
        for x in (".99804508415", ".001894280410", ".000023657796", ".000023657796")
    ]
    if small > F(".691279") or floor <= F(".000015"):
        raise ArithmeticError("small-moment or polynomial comparison failed")
    if any(value > limit for value, limit in zip((a, b, constant, extra), limits)):
        raise ArithmeticError("angular budget exceeded")
    u, v, c, e = limits
    if not (max(small, (u * G + c + e) / (1 - v)) < UPPER and 0 < KG * UPPER < 1):
        raise ArithmeticError("strict bound failed")
    return extra, floor, max(small, (a * G + constant + extra) / (1 - b))


def run():
    raw = Path(__file__).with_name("angular.json").read_bytes()
    if hashlib.sha256(raw).hexdigest() != DIGEST:
        raise ValueError("unexpected angular data")
    data = json.loads(raw)
    alpha = F(data[0][0], 10**16)
    a, b, c, beta = angular(data, 768)
    extra, floor, bound = finish(alpha, a, b, c, beta)
    print("a, b, C (approximate)", *map(float, (a, b, c)))
    print("beta (approximate)", *map(float, beta))
    print("Bernstein lower estimate (approximate)", float(floor))
    print("hemisphere cost (approximate)", float(extra))
    print("comparison value (approximate)", float(bound))
    print("Using the stated external estimates, v_proj <", UPPER, "and KG(3) >", KG)


if __name__ == "__main__":
    run()
