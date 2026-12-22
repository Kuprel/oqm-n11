"""Integer checker for the bound from free sign patterns on a grid of cells. See cells/README.md.

By default it reads the pinned projection intervals. With --cells and --grid it first recomputes
them from the stored patterns. No floating point number is used in accepting the bound.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import lzma
from pathlib import Path
import subprocess

import verify as v
from verify_response import character_weights, pinned

DATA = Path(__file__).resolve().parent / "cells"
PINS = json.loads((DATA / "pins.json").read_text())
CUT = 1024  # odd degrees through 2047
N, H = 2048, 512
OLD = 691981357365093494259608  # verify_wide.ENDPOINT


def unpack(name):
    return lzma.decompress(pinned((DATA / name).read_bytes(), PINS[name]))


def patterns():
    """Check that every stored function is a +-1 pattern on the cells. Return the raw input text."""
    raw = unpack("patterns.txt.xz")
    x = list(map(int, raw.split()))
    count, at = x[0], 1
    v.require(len(raw.splitlines()) == 2 * count + 1, "one line per function")
    for _ in range(2 * count * N):
        sign, jumps = x[at : at + 2]
        k = x[at + 2 : at + 2 + jumps]
        v.require(sign in (1, -1) and len(k) == jumps, "bad sector")
        v.require(all(a < b for a, b in zip([0, *k], [*k, H])), "bad heights")
        at += 2 + jumps
    v.require(at == len(x), "trailing pattern data")
    return raw, count


def intervals(raw, count):
    rows = []
    for line in raw.decode().splitlines():
        n, *x = map(int, line.split())
        v.require(n == 2 * len(rows) + 1 and len(x) == 3 * count, "coefficient row")
        row = list(zip(*[iter(x)] * 3))
        v.require(all(a <= b and e >= 0 for a, b, e in row), "projection interval")
        rows.append(row)
    v.require(len(rows) == CUT, "missing degrees")
    return rows


def rebuild(cells, grid, text, count, expected, jobs):
    """Run the C++ program on consecutive blocks of pairs and compare the joined table exactly."""
    lines = text.splitlines(keepends=True)[1:]
    cuts = [count * i // jobs for i in range(jobs + 1)]

    def run(a, b):
        part = f"{b - a}\n".encode() + b"".join(lines[2 * a : 2 * b])
        cmd = [str(cells.resolve()), str(grid)]
        out = subprocess.run(cmd, input=part, stdout=subprocess.PIPE, check=True).stdout
        return [line.split(b" ", 1) for line in out.splitlines()]

    with ThreadPoolExecutor(jobs) as pool:
        parts = list(pool.map(run, *zip(*((a, b) for a, b in zip(cuts, cuts[1:]) if a < b))))
    table = b"".join(b" ".join([r[0][0], *(x[1] for x in r)]) + b"\n" for r in zip(*parts))
    v.require(table == expected, "projection intervals differ")
    print("All projection intervals recomputed from the patterns.")


def check(cells=None, grid=None, jobs=1):
    text, count = patterns()
    raw = unpack("coefficients.txt.xz")
    if cells is not None:
        rebuild(cells, grid, text, count, raw, jobs)
    rows = intervals(raw, count)
    data = json.loads(pinned((DATA / "law.json").read_bytes(), PINS["law.json"]))
    v.require(len(data["weights"]) == count and len(data["profile"]) == len(data["points"]), "law size")
    law = {"scale": data["scale"], "points": data["points"]}
    law["rows"] = [[w * p for p in data["profile"]] for w in data["weights"]]
    first, residual, tail, _, _ = v.combine(rows, v.rotation(character_weights()), law)
    end = first - residual - tail
    print("Sign pairs, latitudes", count, len(law["points"]))
    print("Units of 10^-24")
    print("First coefficient >=", first)
    print("Residual through 2047 <=", residual)
    print("Degrees above 2047 <=", tail)
    print("Lower numerator", end)
    v.require(end == PINS["endpoint"] and end > OLD, "endpoint mismatch")
    v.require(PINS["grothendieck"] * end > 10**9 * v.UNIT, "reciprocal failed")
    print(f"v_proj >= {end}/{v.UNIT} and K_G(3) < {PINS['grothendieck']}/10^9")
    return end


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cells", type=Path, help="compiled cells/cells.cpp")
    parser.add_argument("--grid", type=Path, help="projection table from cells/rebuild.py")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if (args.cells is None) != (args.grid is None):
        parser.error("--cells and --grid go together")
    check(args.cells, args.grid, args.jobs)
