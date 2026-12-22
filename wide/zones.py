"""Rebuild the band and oscillating sign intervals from integer heights."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
S = 2**52
UNIT = 2**51
RAW_HASH = "4e271f8176d74b94ffe5f60efd71944ba98a465a79234fb07eeceeec6cd618e8"


def pack(law):
    columns = [v for pair in law["bands"] for v in pair] + [w[2] for w in law["waves"]]
    return (
        str(len(columns))
        + "\n"
        + "".join(" ".join(map(str, [len(v)] + v)) + "\n" for v in columns)
    ).encode()


def interval(f):
    x, y = map(int, f.readline().split())
    if abs(x - y) > 14:
        raise ArithmeticError("disjoint integral enclosures")
    return min(x - 5, y - 9), max(x + 5, y + 9)


def square(a, b):
    return (0 if a <= 0 <= b else min(a * a, b * b)), max(a * a, b * b)


def outer(lo, hi, den):
    return [lo * UNIT // den, -((-hi * UNIT) // den)]


def combine(f, law):
    bands = []
    for _ in law["bands"]:
        x = [interval(f) for _ in range(4000)]
        y = [interval(f) for _ in range(4000)]
        col = []
        for j, ((a, b), (c, d)) in enumerate(zip(x[:1024], y[:1024])):
            denom = (4 * j + 3) * S * S
            prod = [a * c, a * d, b * c, b * d]
            energy = (square(a, b)[0] + square(c, d)[0]) * UNIT // (2 * denom)
            col.append(outer(min(prod), max(prod), denom) + [energy])
        bands.append(col)
    mass = sum(row[1] for row in law["waves"])
    lo, hi = [0] * 4000, [0] * 4000
    for sign, w, _ in law["waves"]:
        if sign not in (-1, 1) or w <= 0:
            raise ValueError("invalid oscillating weight")
        for j in range(4000):
            a, b = square(*interval(f))
            if sign < 0:
                a, b = -b, -a
            lo[j] += a * w
            hi[j] += b * w
    if f.read():
        raise ValueError("trailing zonal data")
    waves = [
        outer(a, b, (4 * j + 3) * S * S * mass) for j, (a, b) in enumerate(zip(lo, hi))
    ]
    return (
        json.dumps(dict(bands=bands, waves=waves), separators=(",", ":")) + "\n"
    ).encode()


def replay():
    law = json.loads((ROOT / "law.json").read_bytes())
    with TemporaryDirectory(prefix="n11-zones-") as tmp:
        exe, raw = Path(tmp) / "zones", Path(tmp) / "projections"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                str(ROOT / "zones.cpp"),
                "-o",
                str(exe),
            ],
            check=True,
        )
        with raw.open("wb") as out:
            subprocess.run([str(exe)], input=pack(law), stdout=out, check=True)
        if hashlib.sha256(raw.read_bytes()).hexdigest() != RAW_HASH:
            raise ArithmeticError("unexpected columns")
        with raw.open("rb") as f:
            result = combine(f, law)
        if result != (ROOT / "zones.json").read_bytes():
            raise ArithmeticError("unexpected combined zonal intervals")
        print(
            "All",
            len(law["waves"]) + 2 * len(law["bands"]),
            "zonal columns checked at 4000 degrees.",
        )
        print("Projection stream SHA-256", RAW_HASH)
        print("Combined zonal SHA-256", hashlib.sha256(result).hexdigest())


if __name__ == "__main__":
    replay()
