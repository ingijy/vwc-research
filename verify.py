"""Read-only verification of the VWC research release using the standard library."""

import argparse
import os
import subprocess
import sys
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--lean", action="store_true", help="Also compile the general proof with Lean 4.19.0"
    )
    args = parser.parse_args()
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
        ["src/check_vwc_bounds.py"],
    ]
    for step in steps:
        subprocess.run([sys.executable, "-B", *step], cwd=root, env=env, check=True)
    print("PASS: both witness claims, all 1380 coefficients and the Python controls.", flush=True)
    if args.lean:
        subprocess.run([sys.executable, "-B", "lean/build.py"], cwd=root, env=env, check=True)
    else:
        print("Lean proof not run. Use verify.py --lean for the full replay.")


if __name__ == "__main__":
    main()
