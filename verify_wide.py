"""Integer checker for 2047 sector degrees plus 7999 zonal degrees."""

import json
from pathlib import Path

import verify as v
import verify_dense as dense
from verify_response import pinned

DATA = Path(__file__).resolve().parent / "wide"
TABLE = "60dcbfb14a77ea0751988ef79cebf8ca39f37955afb0b9d948cfbbc2d9993db6"
LAW = "d539f0cdad0878d433d8e8cb5205029a8f45c83b90c6ae204d50dd52446c2722"
ZONES = "e01f3abc5f0ba7fcf05d19d38f7caa4b865f847c5bbb3ae49b3b8682738ce1a6"
PRICES = "83711b14cfc3f0db5a73567710a2a5eea963e58874e2396d7caadb93fd0e5ec5"
ENDPOINT = 691981357365093494259608
BASELINE = 691981348868062473544329
EXPECTED = {
    False: (
        691983028103682800770077,
        1635946694053898012,
        47941006729452031,
        43288926273327736,
        0,
    ),
    True: (
        691982744177232773758566,
        1330707253466806737,
        48013134579043604,
        43349225854936278,
        12755659957755943,
    ),
}
CUT = 1024
S = v.PROFILE_UNIT


def sectors():
    _, rows, _ = dense.inputs()
    for line in pinned((DATA / "coefficients.txt").read_bytes(), TABLE).splitlines():
        n, *x = map(int, line.split())
        v.require(
            n == 2 * len(rows) + 1 and len(x) == dense.COUNT * 3,
            "wrong extended degree",
        )
        triples = list(zip(*[iter(x)] * 3))
        v.require(
            all(a <= b and e >= 0 for a, b, e in triples), "bad sector projection"
        )
        rows.append(triples)
    v.require(len(rows) == CUT, "incomplete sectors")
    return rows


def read(filename, digest):
    return json.loads(pinned((DATA / filename).read_bytes(), digest))


def inputs(full):
    data = read("law.json", LAW)
    zones = read("zones.json", ZONES)
    prices = read("prices.json", PRICES)
    indices = data["ids"]
    v.require(
        len(set(indices)) == len(indices)
        and all(0 <= i < dense.COUNT for i in indices),
        "indices",
    )
    v.require(len(zones["bands"]) == len(data["bands"]) == 3, "bands")
    v.require(all(len(col) == CUT for col in zones["bands"]), "missing projections")
    v.require(len(zones["waves"]) == len(v.DEGREES), "wave coverage")
    v.require(all(l <= h for l, h in zones["waves"]), "wave intervals")
    count = len(indices) + len(data["bands"])
    v.require(len(prices) == count, "price rows")
    for row in prices:
        v.require(
            all(
                type(w) is int and w >= 0 and type(d) is int and 0 < d < 10**11
                for d, w in row
            ),
            "tail price",
        )
    law = {k: data[k] for k in ("scale", "points")}
    law["rows"] = data["rows" if full else "baseline"]
    v.check_law(law, count)
    rows = []
    for j, r in enumerate(sectors()):
        row = [r[i] for i in indices] + [col[j] for col in zones["bands"]]
        v.require(all(l <= h and e >= 0 for l, h, e in row), "component intervals")
        rows.append(row)
    last = []
    if full:
        # The final column averages complete sign pairs. Its exact high
        # degrees are bounded separately and never enter the energy estimate.
        mass = sum(w for _, w, _ in data["waves"])
        v.require(law["points"][-1] == law["scale"] and mass > 0, "unsmoothed latitude")
        law["rows"].append([0] * (len(law["points"]) - 1) + [mass])
        for j, row in enumerate(rows):
            row.append((*zones["waves"][j], 0))
        last = zones["waves"][CUT:]
    return law, rows, prices, last


def confirm(full, terms):
    v.require(terms == EXPECTED[full], "coefficient or tail mismatch")
    first, residual, plain, tail, extra = terms
    end = first - residual - tail - extra
    v.require(end == (ENDPOINT if full else BASELINE), "endpoint mismatch")
    v.require(
        0 < tail <= plain and ENDPOINT > BASELINE > 691978388760545122496191,
        "improvement failed",
    )
    v.require(1445125638 * ENDPOINT > 10**9 * v.UNIT, "reciprocal failed")
    return end


def evaluate(full):
    law, rows, prices, last = inputs(full)
    filt = v.rotation(dense.character_weights())
    first, residual, _, costs, den = v.combine(rows, filt, law)
    count = len(prices)
    # The denominator includes the whole law, even in the two separate tails.
    ordinary = [r[:count] for r in rows]
    rem = [S - sum(col[j][2] for col in ordinary) for j in range(count)]
    v.require(min(rem) >= 0, "excess energy")
    plain = v.ceil(v.UNIT * sum(x * max(c) for x, c in zip(rem, costs[:count])), den)
    tail = dense.sharpen(ordinary, costs[:count], den, prices)
    v.require(0 <= tail <= plain, "invalid tail")
    extra = 0
    if full:
        total = sum(map(sum, law["rows"]))
        mass = sum(law["rows"][-1])
        extra = sum(
            v.ceil(v.UNIT * mass * max(-l, h) * num, total * S * div)
            for (l, h), (num, div) in zip(last, filt[CUT:])
        )
    print("Including oscillating signs" if full else "Without oscillating signs")
    print("Probability denominator", sum(map(sum, law["rows"])))
    print("Units of 10^-24")
    print("First coefficient >=", first)
    print("Residual through 2047 <=", residual)
    print("Plain ordinary tail <=", plain)
    print("Corrected ordinary tail <=", tail)
    print("Oscillating tail <=", extra)
    print("Lower numerator before correction", first - residual - plain - extra)
    print("Lower numerator after correction", first - residual - tail - extra)
    return confirm(full, (first, residual, plain, tail, extra))


if __name__ == "__main__":
    evaluate(False)
    evaluate(True)
