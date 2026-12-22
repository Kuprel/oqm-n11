"""Check the sign response certificate for N11 without any external archive.

By default check the pinned integer projection table. With --profiles, rebuild
it from the sign heights first. All comparisons use integer arithmetic.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

import verify as v


DATA = Path(__file__).resolve().parent / "response"
SIGNS = "d08f08240721287d1e0fe176bc1f7b495ebf2eb94439dfac2572e6e2a08e258f"
TABLE = "bca2b1d36a0eb90ec0eed09b59e9d329029ed0d3898859e801eee3be359100b6"
COUNT = 154
MARGIN = 691971423797253196237528


def character_weights():
    d = 8003
    products = (s*(d-s) for s in range(1, d, 2))
    return [p*(2*d*d+3*p) for p in products]


def validate(data):
    v.check_law(data, COUNT)
    for key in ("f", "g"):
        profiles = data[key]
        v.require(len(profiles) == COUNT, "profile count")
        for row in profiles:
            v.require(len(row) == 512 and all(type(h) is int and -128 < h < 128 for h in row),
                      "height outside half-grid")
    v.require(all(sum(r) > 0 for r in data["rows"]), "unused pair")


def pinned(raw, digest):
    v.require(sha256(raw).hexdigest() == digest, "digest mismatch")
    return raw


def inputs(profiles=None):
    data = json.loads(pinned((DATA / "signs.json").read_bytes(), SIGNS))
    validate(data)
    raw = pinned((DATA / "coefficients.txt").read_bytes(), TABLE)
    if profiles is not None:
        text = str(COUNT) + "\n" + v.pack_heights(data["f"] + data["g"])
        result = subprocess.run([str(profiles.resolve()), "--batch"], input=text.encode(),
                                stdout=subprocess.PIPE, check=True)
        v.require(result.stdout == raw, "rebuilt projections differ")
        print("All projection intervals rebuilt from the sign heights.")
    return data, v.table(raw.decode(), None, COUNT)


def check(profiles=None):
    data, rows = inputs(profiles)
    filt = v.rotation(character_weights())
    a, e, t, costs, den = v.combine(rows, filt, data)
    v.require(a-e-t == 691971414757657246469574, "uncorrected bound")
    corrected = v.sharpen(rows, costs, den, v.ANGLES)
    v.require(0 <= corrected <= t, "tail comparison")
    v.require(a-e-corrected == MARGIN, "response endpoint")
    v.require(v.UNIT*10**9 < MARGIN*1445146383, "reciprocal comparison")
    print("Pairs, latitudes, nonzero weights", COUNT, len(data["points"]),
          sum(bool(x) for row in data["rows"] for x in row))
    print("Units of 10^-24")
    print("First coefficient >=", a)
    print("Residual <=", e)
    print("Tail before disagreements <=", t)
    print("Tail after disagreements <=", corrected)
    print(f"v_proj >= {MARGIN}/{v.UNIT}")
    print("K_G(3) < 1.445146383")
    return MARGIN


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profiles", type=Path, help="compiled profiles.cpp for a full rebuild")
    check(parser.parse_args().profiles)
