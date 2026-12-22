"""Audit the named results and replay the N11 library from this repository."""
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORTS = {
    "response": (32, ["checks/CheckWerner.lean"]),
    "series": (15, ["checks/CheckVisibilitySeries.lean"]),
    "dense": (13, ["N11/Dense/*.lean"]),
    "wide": (7, ["N11/Wide/Endpoint.lean", "N11/Upper/Moments.lean"]),
    "identity": (5, ["N11/Wide/Identity.lean"]),
    "cells": (4, ["N11/Cells/Identity.lean"]),
    "directions": (4, ["N11/AllDirections.lean"]),
    "angular": (4, ["N11/Upper/Angular.lean"]),
}


def lake(*args, source=None):
    result = subprocess.run(
        ["lake", *args], cwd=ROOT, text=True, input=source,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout.splitlines()


def targets(groups):
    names = []
    for group in groups:
        expected, patterns = REPORTS[group]
        found = []
        for pattern in patterns:
            for path in sorted(ROOT.glob(pattern)):
                found.extend(re.findall(r"^#print axioms (\S+)", path.read_text(), re.M))
        if len(found) != expected or len(set(found)) != expected:
            raise ValueError(f"Expected {expected} distinct {group} declarations")
        names.extend(found)
    return names


def run(*groups):
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    names = targets(groups or REPORTS)
    lake("env", "lean", "--version")
    lake("build", "N11")
    # Import compiled modules. Only the selected print commands vary by audit.
    source = (ROOT / "Audit.lean").read_text()
    source += "".join(f"\n#print axioms {name}\n" for name in names)
    lines = lake("env", "lean", "--stdin", source=source)
    for name in names:
        if f"'{name}' does not depend on any axioms" in lines:
            continue
        prefix = f"'{name}' depends on axioms: ["
        matches = [s[len(prefix):-1] for s in lines if s.startswith(prefix) and s.endswith("]")]
        if len(matches) != 1 or set(matches[0].split(", ")) - ALLOWED:
            raise ValueError(f"Unexpected or missing axiom report for {name}")
    print(f"Checked {len(names)} named axiom reports.", flush=True)

    modules = {"N11"} | {
        ".".join(p.relative_to(ROOT).with_suffix("").parts)
        for p in (ROOT / "N11").rglob("*.lean")
    }
    for action, log in [("auditing", lines), ("replaying", lake("env", "leanchecker", "-v", "N11"))]:
        seen = [line.split()[1] for line in log if line.startswith(action + " ")]
        if set(seen) != modules or len(seen) != len(modules):
            raise ValueError(f"Module mismatch during {action}: {set(seen) ^ modules}")
    print(f"Axiom audit and kernel replay passed for all {len(modules)} N11 modules.")


if __name__ == "__main__":
    run()
