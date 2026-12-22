"""Integer replay for the 2,048-sector N11 certificate. Python 3.9+."""

import argparse
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import verify as v
from verify_response import character_weights, pinned

DATA = Path(__file__).resolve().parent / "dense"
SIGNS = "611e8d556ef6cd4b09e1dd97139789f5a209f5e972e738a5829b5cbd95c6506c"
PRICES = "b0793b19f8c6184308b213538d85c8e6608b23364166cc1263b99ad98401a53d"
TABLE = "8b1ed2cf8a6986455423feffea7430e0bf18e3eed56311029f007f04a8abab04"
GRID = "2e5371606996a27fb5e138238f5e8e5f604cfe78610b44f92fbf9ee26cb9dbc7"
COUNT = 178
PRICE_SCALE = 10**6
ANGLE_SCALE = 10**12
MARGIN = 691978388747396157714813
UNADJUSTED = 691978364714793494336062


def validate(data, prices):
    v.check_law(data, COUNT)
    for key in ("f", "g"):
        v.require(len(data[key]) == COUNT, "profile count")
        for h in data[key]:
            v.require(
                len(h) == 1024 and all(type(x) is int and -512 < x < 512 for x in h),
                "invalid height",
            )
    v.require(all(sum(w) > 0 for w in data["rows"]), "unused pair")
    v.require(len(prices) == COUNT, "wrong price count")
    for row in prices:
        for d, p in row:
            v.require(type(d) is int and 0 < d < ANGLE_SCALE // 4, "invalid angle")
            v.require(type(p) is int and p >= 0, "negative or noninteger price")


def rebuild(binary, data, expected):
    with TemporaryDirectory(prefix="n11-dense-") as tmp:
        path = Path(tmp) / "grid.bin"
        with path.open("wb") as out:
            subprocess.run([str(binary.resolve()), "--grid"], stdout=out, check=True)
        if sys.byteorder == "little":
            digest = sha256()
            with path.open("rb") as f:
                for block in iter(lambda: f.read(2**20), b""):
                    digest.update(block)
            v.require(digest.hexdigest() == GRID, "unexpected vertical grid")
        text = str(COUNT) + "\n" + v.pack_heights(data["f"] + data["g"])
        result = subprocess.run(
            [str(binary.resolve()), "--batch", str(path)],
            input=text.encode(),
            stdout=subprocess.PIPE,
            check=True,
        )
        v.require(result.stdout == expected, "projection intervals differ")
        print("All dense projection intervals rebuilt from heights.")


def inputs(binary=None):
    data = json.loads(pinned((DATA / "signs.json").read_bytes(), SIGNS))
    prices = json.loads(pinned((DATA / "prices.json").read_bytes(), PRICES))
    validate(data, prices)
    raw = pinned((DATA / "coefficients.txt").read_bytes(), TABLE)
    if binary is not None:
        rebuild(binary, data, raw)
    return data, v.table(raw.decode(), None, COUNT), prices


def envelope(a, b, odd):
    """Bound FIX*|P_k(a/b)| for every k >= n from the last two odd values.

    Bonnet's identity recovers P_(n-1) with an exact rational denominator.
    The energy at (P_(n-1),P_n) bounds all subsequent degrees.
    """
    v.require(0 < a < b and len(odd) >= 2, "invalid energy arguments")
    n = 2 * len(odd) - 1
    x, y = odd[-2:]
    ex, ey = (n - 2) * (n - 1) // 2, n * (n + 1) // 2
    i = (n - 1) * b * b
    j = n * b * b - (2 * n - 1) * a * a
    # Bound b*|P_(n-1) - (a/b) P_n| on the same mesh.
    z = v.ceil(abs(i * x + j * y) + i * ex + abs(j) * ey, (2 * n - 1) * a)
    square = (abs(y) + ey) ** 2 + v.ceil(z * z, b * b - a * a)
    return min(v.FIX, 1 + isqrt(square))


def constraint(delta):
    b = ANGLE_SCALE
    a = b - delta
    c, d = 2 * a * a - b * b, b * b
    p = v.legendre(a, b)
    q = v.legendre(c, d)
    charge = [
        v.FIX - 2 * x + y + 3 * (n * (n + 1) // 2) for n, x, y in zip(v.DEGREES, p, q)
    ]
    far = v.FIX + 2 * envelope(a, b, p) + envelope(c, d, q)
    return charge, far


def sharpen(rows, costs, den, prices):
    shifts = {t: constraint(t) for t in {d for row in prices for d, _ in row}}
    scale = PRICE_SCALE * v.FIX
    total = 0
    for i, (cost, row) in enumerate(zip(costs, prices)):
        peak = max(cost)
        energy = [layer[i][2] for layer in rows]
        remaining = v.PROFILE_UNIT - sum(energy)
        v.require(remaining >= 0, "inconsistent energy")
        correction = [0] * len(cost)
        far = 0
        for t, w in row:
            charges, beyond = shifts[t]
            correction = [x + w * y for x, y in zip(correction, charges)]
            far += w * beyond
        cap = max(
            peak * far, max(x * scale + peak * y for x, y in zip(cost, correction))
        )
        known = peak * sum(x * y for x, y in zip(energy, correction))
        local = remaining * cap + known
        v.require(local >= 0, "negative tail charge")
        total += min(local, remaining * peak * scale)
    return v.ceil(v.UNIT * total, den * scale)


def check(binary=None):
    data, rows, prices = inputs(binary)
    a, e, t, costs, den = v.combine(rows, v.rotation(character_weights()), data)
    corrected = sharpen(rows, costs, den, prices)
    end = a - e - corrected
    print(
        "Components, latitudes, positive weights",
        COUNT,
        len(data["points"]),
        sum(x > 0 for w in data["rows"] for x in w),
    )
    print("Probability denominator", sum(map(sum, data["rows"])))
    print("Units of 10^-24")
    print("First coefficient >=", a)
    print("Absolute residual <=", e)
    print("Tail before correction <=", t)
    print("Tail after correction <=", corrected)
    print("Lower numerator before correction", a - e - t)
    print("Lower numerator after correction", end)
    v.require(0 <= corrected <= t, "invalid tail")
    v.require(
        a >= 691979399732257324887814
        and e + corrected <= 548954057453775980 + 462030803713397021,
        "Lean inputs",
    )
    v.require(a - e - t == UNADJUSTED and end == MARGIN, "endpoint mismatch")
    v.require(1445131837 * MARGIN > 10**9 * v.UNIT, "reciprocal comparison")
    print("v_proj >=", MARGIN, "/", v.UNIT, "and K_G(3) < 1.445131837")
    return end


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profiles", type=Path, help="compiled dense.cpp executable")
    check(parser.parse_args().profiles)
