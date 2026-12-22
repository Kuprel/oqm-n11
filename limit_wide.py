"""Bound the coefficient margin for the enlarged family. See wide/LIMIT.md.

All angular subintervals use exact integer comparisons. The continuum of
small-first-coefficient responses is covered by a separate norm estimate.
"""

import json

import strip
from verify import ceil, require
import verify_wide as cert

MESH = 10**26
DEN = 10**12
LIMIT = 69198245
SCORE_DEN = 2 * DEN * cert.S * MESH


def strip_column():
    """Extend the earlier equatorial strip with its exact recurrence."""

    def values(h):
        r = 2 * strip.BASE
        a, b = 1, 2 * h
        for k in range(2, 2049):
            c, rem = divmod((2 * k - 1) * 2 * h * b - (k - 1) * r * r * a, k)
            require(not rem, "strip recurrence")
            if k % 2 == 0:
                yield a * r * r - c
            a, b = b, c

    for j, (x, y) in enumerate(zip(values(strip.HEIGHT), values(0))):
        u = (2 * x - y) ** 2 * cert.S
        den = (4 * j + 3) * (2 * strip.BASE) ** (4 * j + 4)
        yield u // den, ceil(u, den), u // den


def wave_check(waves):
    # For a common sign with m jumps the integral against x is
    # (1 - 2*sum_j (-1)^j h_j^2) / 2, indexed from the north pole.
    unit = 2**22
    for sign, w, heights in waves:
        require(sign in (-1, 1) and type(w) is int and w > 0, "pair")
        require(
            all(type(h) is int and 0 < h < unit for h in heights)
            and heights == sorted(set(heights), reverse=True),
            "knot order",
        )
        area = unit**2 - 2 * sum((-1) ** k * h * h for k, h in enumerate(heights))
        require(3 * area**2 * 1000 <= 6 * 4 * unit**4, "large first coefficient")
    require((69 * 1000 + 31 * 6) * 1000 < LIMIT, "small-coefficient class")


def models(dual):
    require(
        len(dual) == 1024
        and type(dual[0]) is int
        and dual[0] == DEN
        and all(type(d) is int and 100 * abs(d) <= 69 * DEN for d in dual[1:]),
        "functional",
    )
    zones = cert.read("zones.json", cert.ZONES)
    cols = list(zip(*cert.sectors())) + zones["bands"] + [list(strip_column())]
    require(len(cols) == 182 and all(len(col) == 1024 for col in cols), "family")
    curv = [(2 * j + 1) * (j + 1) for j in range(1024)]
    for col in cols:
        a = [d * (lo + hi) for d, (lo, hi, _) in zip(dual, col)]
        radius = sum(abs(d) * (hi - lo) for d, (lo, hi, _) in zip(dual, col))
        k = sum(abs(w) * n for w, n in zip(a, curv))
        yield a, radius * MESH + k, k * MESH


def polynomial(j, s):
    a, b = s * s - j * j, s * s
    x, y = MESH, a * MESH // b
    p = [y]
    for n in range(2, 2048):
        x, y = y, ((2 * n - 1) * a * y - (n - 1) * b * x) // (n * b)
        if n % 2:
            p.append(y)
    return p


def prove(data):
    target = LIMIT * SCORE_DEN // 10**8

    def endpoint(j, s, needed):
        p = polynomial(j, s)
        out = {}
        for i in needed:
            a, radius, _ = data[i]
            value = abs(sum(b * q for b, q in zip(a, p))) + radius
            if value >= target:
                raise ArithmeticError("point violates the proposed ceiling")
            out[i] = value
        return out

    def visit(j, d, left, right):
        scale = 2 << (2 * d)
        active = [
            i
            for i, value in left.items()
            if (target - max(value, right[i])) * scale <= data[i][2]
        ]
        if not active:
            return 1, d
        if d >= 28:
            raise ArithmeticError("incomplete angular proof")
        mid = endpoint(2 * j + 1, 2 << d, active)
        n, x = visit(j * 2, d + 1, {i: left[i] for i in active}, mid)
        m, y = visit(j * 2 + 1, d + 1, mid, {i: right[i] for i in active})
        return n + m, max(x, y)

    ids = range(len(data))
    return visit(0, 0, endpoint(0, 1, ids), endpoint(1, 1, ids))


def run():
    law = cert.read("law.json", cert.LAW)
    wave_check(law["waves"])
    dual = json.loads((cert.DATA / "functional.json").read_bytes())
    data = list(models(dual))
    count, depth = prove(data)
    width = 69235534478 * 10**13 - cert.ENDPOINT
    space = LIMIT * 10**16 - cert.ENDPOINT
    require(0 < 1000 * space < 3 * width, "relative comparison")
    print(
        "Checked", len(data), "columns over", count, "angular intervals, depth", depth
    )
    print(
        "Included all",
        len(law["waves"]),
        "alternating pairs by the first-coefficient test.",
    )
    print("Enlarged family coefficient margin <", LIMIT, "/ 10^8")
    print("Room above the current lower bound <", space, "/ 10^24")
    return count, depth


if __name__ == "__main__":
    run()
