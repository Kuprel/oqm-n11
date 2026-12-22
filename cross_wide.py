"""Second integer accounting for N11. See wide/README.md.

Sum the character weights directly. Use a binary Legendre grid and symmetric
product bounds. Each ordinary block is charged separately. The oscillating
group is treated as an exact latitude-one contribution at every degree.
"""

from cross_dense import chain
from cross_response import GRID, ODD, SCALE, UNIT, direct, polynomial, up
from verify import require, rotation
import verify_wide as main
from verify_response import character_weights


def cross(full):
    law, rows, prices, extra = main.inputs(full)
    filt = list(direct(character_weights()))
    require(filt == rotation(character_weights()), "character mismatch")
    polys = [list(polynomial(t, law["scale"])) for t in law["points"]]
    shifts = {s: chain(s) for s in {s for row in prices for s, _ in row}}
    total = sum(map(sum, law["rows"]))
    pay = total * GRID * SCALE
    k = len(rows)
    err = [n * (n + 1) // 2 for n in ODD]
    band = 10**6 * GRID
    center, width = [0] * k, [0] * k
    raw = adjusted = 0
    for i, price in enumerate(prices):
        weights = law["rows"][i]
        support = [(w, p) for w, p in zip(weights, polys) if w]
        h = sum(weights)
        if h == 0:
            continue
        values = [sum(w * p[j] for w, p in support) for j in range(len(ODD))]
        energy = []
        for j, layer in enumerate(rows):
            lo, hi, e = layer[i]
            energy.append(e)
            center[j] += (lo + hi) * values[j]
            width[j] += (hi - lo) * abs(values[j]) + 2 * max(-lo, hi) * h * err[j]
        rest = SCALE - sum(energy)
        require(rest >= 0, "invalid remainder")
        costs = (
            [0] * k
            + [
                up((abs(values[j]) + h * err[j]) * p, q)
                for j, (p, q) in enumerate(filt[k:], k)
            ]
            + [0]
        )
        peak = max(costs)
        z = [0] * len(costs)
        for s, w in price:
            for j, x in enumerate(shifts[s]):
                z[j] += w * peak * x
        cap = max(x * band + y for x, y in zip(costs, z))
        alt = rest * cap + sum(e * t for e, t in zip(energy, z))
        require(alt >= 0, "negative price")
        raw += rest * peak
        adjusted += min(alt, rest * peak * band)

    wave_tail = 0
    if full:
        h = law["rows"][-1][-1]
        require(h == sum(law["rows"][-1]), "wave latitude")
        for j, row in enumerate(rows):
            lo, hi, _ = row[-1]
            center[j] += (lo + hi) * h * GRID
            width[j] += (hi - lo) * h * GRID
        for (a, b), (p, q) in zip(extra, filt[k:]):
            wave_tail += up((abs(a + b) + b - a) * UNIT * h * p, 2 * total * SCALE * q)
    first = (center[0] - width[0]) * UNIT * filt[0][0] // (2 * pay * filt[0][1])
    cost = sum(
        up((abs(center[j]) + width[j]) * UNIT * p, 2 * pay * q)
        for j, (p, q) in enumerate(filt[1:k], 1)
    )
    values = (
        first,
        cost,
        up(UNIT * raw, pay),
        up(UNIT * adjusted, pay * band),
        wave_tail,
    )
    print("Including oscillating signs" if full else "Without oscillating signs")
    print("Direct sums agree for all", len(filt), "character multipliers.")
    print("Independent estimates in units of 10^-24", *values)
    print("Independent lower numerator", first - cost - values[3] - wave_tail)
    return main.confirm(full, values)


if __name__ == "__main__":
    cross(False)
    cross(True)
