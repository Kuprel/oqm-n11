"""Replay one additional axially symmetric sign, including the reweighted mixture."""

from fractions import Fraction
import json

import cross_dense
import verify as v
import verify_dense as dense

DIGEST = "a632c3ee05a8fa963dc917a8b5dd1279473f97bb61208ac7af9752e7d080ba48"
HEIGHT = 9
BASE = 2048
SCALE = v.PROFILE_UNIT
FIRST = 691979399906070189138850
RESIDUAL = 549130094407507887
TAIL = 462015430659134772
UNADJUSTED = 691978364727548187517210
MARGIN = 691978388760545122496191


def zonal(h):
    """Yield (P_(n-1) - P_(n+1)) at h/BASE as exact integer fractions."""
    r = 2 * BASE
    a, b = 1, 2 * h
    for k in range(2, 1025):
        # Invariant at entry: b = r^(k-1) P_(k-1), a = r^(k-2) P_(k-2).
        c, rem = divmod((2 * k - 1) * 2 * h * b - (k - 1) * r * r * a, k)
        v.require(rem == 0, "inexact zonal step")
        if k % 2 == 0:
            yield a * r * r - c, r**k
        a, b = b, c


def column():
    """Projection product and average energy coincide for identical signs."""
    for n, (a, r), (b, s) in zip(v.DEGREES, zonal(HEIGHT), zonal(0)):
        v.require(r == s, "zonal denominator")
        top, bot = (2 * a - b) ** 2 * SCALE, (2 * n + 1) * r**2
        yield top // bot, v.ceil(top, bot), top // bot


def independent_column():
    """Use the Legendre derivative identity with rational arguments."""
    x = Fraction(HEIGHT, BASE)
    a, b = Fraction(1), x
    zero = Fraction(1)
    for n in range(1, 1024):
        if n % 2 == 1:
            u = (2 * (a - x * b) - zero) / (n + 1)
            c = (2 * n + 1) * u**2 * SCALE
            low = c.numerator // c.denominator
            yield low, -(-c.numerator // c.denominator), low
            zero = -zero * n / (n + 1)
        a, b = b, ((2 * n + 1) * x * b - n * a) / (n + 1)


def inputs():
    law, rows, prices = dense.inputs()
    data = json.loads(dense.pinned((dense.DATA / "strip.json").read_bytes(), DIGEST))
    v.require((data["height"], data["denominator"]) == (HEIGHT, BASE), "strip height")
    law["rows"] = data["rows"]
    v.check_law(law, dense.COUNT + 1)
    v.require(all(sum(w) > 0 for w in law["rows"]), "unused component")
    terms = list(column())
    v.require(
        len(terms) == len(rows) and terms == list(independent_column()),
        "strip projections",
    )
    for row, item in zip(rows, terms):
        row.append(item)
    prices.append([])  # Retain the plain tail estimate for this pair.
    return law, rows, prices


def check():
    law, rows, prices = inputs()
    a, e, t, costs, den = v.combine(rows, v.rotation(dense.character_weights()), law)
    y = dense.sharpen(rows, costs, den, prices)
    v.require((a, e, y) == (FIRST, RESIDUAL, TAIL), "coefficient bounds")
    v.require(0 <= y <= t and a - e - t == UNADJUSTED, "plain bound")
    v.require(a - e - y == MARGIN and MARGIN > dense.MARGIN, "endpoint")
    v.require(1445131837 * MARGIN > 10**9 * v.UNIT, "reciprocal")
    print("Both exact strip projection formulas agree on all", len(rows), "degrees.")
    print("Strip weight", sum(law["rows"][-1]), "/", sum(map(sum, law["rows"])))
    print("Units of 10^-24")
    print("First coefficient >=", a)
    print("Absolute residual <=", e)
    print("Tail before correction <=", t)
    print("Tail after correction <=", y)
    print("Lower numerator before correction", a - e - t)
    print("Lower numerator after correction", a - e - y)
    print("Gain over the sector mixture", MARGIN - dense.MARGIN)
    return MARGIN


if __name__ == "__main__":
    check()
    cross_dense.cross(inputs, UNADJUSTED, MARGIN)
