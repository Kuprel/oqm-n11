"""Recompute every projection interval of the cell certificate from the stored patterns.

Run from N11 with python3 -B cells/rebuild.py [jobs]. It needs a C++ compiler with GMP, about 4.4 GB
of temporary disk space and no other data. The projection table is the one in wide/rebuild.py.
"""

from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import verify_cells  # noqa: E402

SOURCE = "d5b8e708549bf67b8e8eb4427f1aa6e56bbe8ecbc0ab18b1ec57590b3f54c8c7"
GRID = "013c1402d687d37b294e765a362d7f28a6933571382f53a6605d6744848d7ef6"


def build(source, target):
    cmd = [os.environ.get("CXX", "c++"), "-O3", "-std=c++17", *os.environ.get("CXXFLAGS", "").split()]
    if sys.platform == "darwin" and shutil.which("brew"):
        root = subprocess.check_output(["brew", "--prefix", "gmp"], text=True).strip()
        cmd += ["-isystem", root + "/include", "-L" + root + "/lib"]
    subprocess.run([*cmd, str(source), *os.environ.get("LDFLAGS", "").split(), "-lgmpxx", "-lgmp", "-o", str(target)], check=True)


def replay(tmp, jobs):
    text = (HERE.parent / "dense/dense.cpp").read_bytes().replace(b"K=1023", b"K=2047")
    if sha256(text).hexdigest() != SOURCE:
        raise ValueError("unexpected C++ source")
    (tmp / "wide.cpp").write_bytes(text)
    build(tmp / "wide.cpp", tmp / "wide")
    build(HERE / "cells.cpp", tmp / "cells")
    grid = tmp / "grid.bin"
    with grid.open("wb") as out:
        subprocess.run([str(tmp / "wide"), "--grid"], stdout=out, check=True)
    digest = sha256()
    with grid.open("rb") as f:
        for block in iter(lambda: f.read(2**20), b""):
            digest.update(block)
    if sys.byteorder == "little" and digest.hexdigest() != GRID:
        raise ArithmeticError("projection table mismatch")
    verify_cells.check(tmp / "cells", grid, jobs)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="n11-cells-") as scratch:
        replay(Path(scratch), int(sys.argv[1]) if len(sys.argv) > 1 else 4)
