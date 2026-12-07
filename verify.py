"""Read-only verification of the VWC research release using the standard library."""

import os
from pathlib import Path
import subprocess
import sys


def main():
    root = Path(__file__).resolve().parent
    env = os.environ.copy()
    # The original small-graph controls use Python assertions.
    env.pop("PYTHONOPTIMIZE", None)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    steps = [
        ["vwc_recount.py", "."],
        ["src/verify_edges.py", "data/witness_lc", "data/witness_unimodal"],
        ["src/make_witnesses.py", "--check"],
        ["src/check_lower_bounds.py"],
        ["src/check_controls.py"],
    ]
    for step in steps:
        subprocess.run([sys.executable, "-B", *step], cwd=root, env=env, check=True)
    print("PASS: both witness claims, all 1380 coefficients and the release controls.")


if __name__ == "__main__":
    main()
