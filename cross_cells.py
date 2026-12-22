"""Second integer accounting for the cell certificate. See cells/README.md.

All pairs share one latitude profile. So first average the Legendre values over the latitudes, then
average the projection intervals over the pairs, and multiply once per degree. The multipliers are
direct sums and the Legendre values use a binary grid, unlike in verify_cells.py.
"""

import json

from cross_response import GRID, ODD, SCALE, UNIT, direct, polynomial, up
from verify import require
import verify_cells as main
from verify_response import character_weights, pinned

SLACK = 10**12  # the two counts round differently, by far less than this many units of 10^-24


def cross():
    _, count = main.patterns()
    rows = main.intervals(main.unpack("coefficients.txt.xz"), count)
    law = json.loads(pinned((main.DATA / "law.json").read_bytes(), main.PINS["law.json"]))
    weights, profile = law["weights"], law["profile"]
    require(len(weights) == count and len(profile) == len(law["points"]), "law size")
    require(all(type(x) is int and x >= 0 for x in weights + profile), "negative weight")
    total, mass = sum(weights), sum(profile)
    filt = list(direct(character_weights()))
    polys = [list(polynomial(t, law["scale"])) for t in law["points"]]
    value = [sum(p * q[j] for p, q in zip(profile, polys)) for j in range(len(ODD))]
    slip = [mass * (n * (n + 1) // 2) for n in ODD]
    pay = 2 * total * mass * GRID * SCALE
    first = cost = 0
    for j, row in enumerate(rows):
        center = sum(w * (a + b) for w, (a, b, _) in zip(weights, row))
        width = sum(w * (b - a) for w, (a, b, _) in zip(weights, row))
        near, spread = center * value[j], width * abs(value[j]) + (abs(center) + width) * slip[j]
        p, q = filt[j]
        if j == 0:
            first = (near - spread) * UNIT * p // (pay * q)
        else:
            cost += up((abs(near) + spread) * UNIT * p, pay * q)
    rest = [SCALE - sum(row[i][2] for row in rows) for i in range(count)]
    require(min(rest) >= 0, "negative remaining energy")
    peak = max(up((abs(value[j]) + slip[j]) * p, q) for j, (p, q) in enumerate(filt) if j >= len(rows))
    tail = up(2 * UNIT * peak * sum(w * r for w, r in zip(weights, rest)), pay)
    end = first - cost - tail
    print("Independent estimates in units of 10^-24", first, cost, tail)
    print("Independent lower numerator", end)
    require(abs(end - main.PINS["endpoint"]) <= SLACK, "the two counts disagree")
    require(main.PINS["grothendieck"] * end > 10**9 * UNIT, "reciprocal failed")
    print("Difference from the first count", end - main.PINS["endpoint"])
    return end


if __name__ == "__main__":
    cross()
