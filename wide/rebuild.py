"""Compile the 2047-degree extension and check all sector projections.

Run from N11 with python3 -B wide/rebuild.py. The temporary grid
needs about 4.4 GB. No optimizer or external data are needed.
"""

from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
DENSE = HERE.parent / "dense"
SOURCE = "d5b8e708549bf67b8e8eb4427f1aa6e56bbe8ecbc0ab18b1ec57590b3f54c8c7"
GRID = "013c1402d687d37b294e765a362d7f28a6933571382f53a6605d6744848d7ef6"
TABLE = "b59230a13bfbef66d2092d53f34d8b8e018e1cc5633903798dd2a418916ee078"


def replay(tmp):
    src = (DENSE / "dense.cpp").read_bytes().replace(b"K=1023", b"K=2047")
    if sha256(src).hexdigest() != SOURCE:
        raise ValueError("unexpected C++ source")
    source, exe, grid = tmp / "wide.cpp", tmp / "wide", tmp / "grid.bin"
    source.write_bytes(src)
    cmd = [os.environ.get("CXX", "c++"), "-O3", "-std=c++17"]
    if sys.platform == "darwin" and shutil.which("brew"):
        root = subprocess.check_output(["brew", "--prefix", "gmp"], text=True).strip()
        cmd.extend(["-isystem", root + "/include", "-L" + root + "/lib"])
    subprocess.run(cmd + [str(source), "-lgmpxx", "-lgmp", "-o", str(exe)], check=True)
    with grid.open("wb") as out:
        subprocess.run([str(exe), "--grid"], stdout=out, check=True)
    if sys.byteorder == "little":
        h = sha256()
        with grid.open("rb") as inp:
            for part in iter(lambda: inp.read(2**20), b""):
                h.update(part)
        if h.hexdigest() != GRID:
            raise ArithmeticError("vertical grid mismatch")
        print("Grid SHA-256", GRID, flush=True)
    data = json.loads((DENSE / "signs.json").read_bytes())
    profiles = data["f"] + data["g"]
    if len(data["f"]) != 178 or len(data["g"]) != 178:
        raise ValueError("missing height vectors")
    raw = "178\n" + "".join(" ".join(map(str, h)) + "\n" for h in profiles)
    out = subprocess.check_output([str(exe), "--batch", str(grid)], input=raw.encode())
    old = (DENSE / "coefficients.txt").read_bytes()
    new = (HERE / "coefficients.txt").read_bytes()
    if out != old + new or sha256(out).hexdigest() != TABLE:
        raise ArithmeticError("projection table mismatch")
    print("Matched all 1024 rows for all 178 components.")
    print("Combined SHA-256", TABLE)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="n11-wide-") as scratch:
        replay(Path(scratch))
