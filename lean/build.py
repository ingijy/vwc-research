"""Clean Lean 4.19 replay of VWC. Run from any working directory."""

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
TOOLCHAIN = "leanprover/lean4:v4.19.0"
MODULE_COUNT = 57
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ENDPOINTS = {
    "VWCConvolutionHall.vwc_bounds",
    "VWCConvolutionHall.rank_bounds",
    "VWCConvolutionHall.counterexample_bounds",
    "Audit.thresholds",
}


def compile_order(sources):
    order, done, active = [], set(), set()

    def visit(name):
        if name in done:
            return
        if name in active:
            raise ValueError(f"Import cycle at {name}")
        active.add(name)
        source = sources[name].read_text(encoding="utf-8")
        rejected = re.search(
            r"\b(?:sorry(?:Ax)?|admit|native_decide|unsafe)\b"
            r"|(?m:^\s*(?:(?:private|protected)\s+)?axiom\b)",
            source,
        )
        if rejected:
            raise ValueError(f"Rejected {rejected[0].strip()} in {name}")
        for line in source.splitlines():
            if not line.startswith("import "):
                continue
            for dependency in line.split()[1:]:
                if dependency in sources:
                    visit(dependency)
                elif dependency != "Std":
                    raise ValueError(f"Unexpected dependency {dependency} in {name}")
        active.remove(name)
        done.add(name)
        order.append(name)

    for name in sorted(sources):
        visit(name)
    return order


def audit_output(text, *, final=False):
    seen = set()
    for line in text.splitlines():
        match = re.fullmatch(
            r"'([^']+)' (?:does not depend on any axioms|"
            r"depends on axioms: \[([^\]]*)\])",
            line,
        )
        if not match:
            if line.strip() and line != "true":
                raise ValueError(f"Unexpected Lean output: {line}")
            continue
        theorem, raw = match.groups()
        extra = (set(raw.split(", ")) if raw else set()) - ALLOWED
        if extra:
            raise ValueError(f"Unapproved axioms for {theorem}: {sorted(extra)}")
        seen.add(theorem)
    if final and seen != ENDPOINTS:
        raise ValueError(f"Unexpected endpoint set: {sorted(seen ^ ENDPOINTS)}")


def main():
    lean = shutil.which(os.environ.get("LEAN") or "lean")
    if not lean:
        sys.exit("Install Lean 4.19.0 or set LEAN to its executable.")
    # Keep the name of an elan proxy intact, including when it is a symlink.
    lean = os.path.abspath(lean)
    sources = {p.stem: p for p in ROOT.glob("VWC*.lean")}
    if len(sources) != MODULE_COUNT or "VWCConvolutionHall" not in sources:
        sys.exit(f"Expected {MODULE_COUNT} VWC modules including VWCConvolutionHall.")
    if (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip() != TOOLCHAIN:
        sys.exit(f"Expected {TOOLCHAIN}")
    order = compile_order({**sources, "Audit": ROOT / "Audit.lean"})
    order.remove("Audit")
    with TemporaryDirectory(prefix="vwc-lean-") as tmp:
        folder = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp)
        shutil.copyfile(ROOT / "lean-toolchain", folder / "lean-toolchain")

        def run(*args):
            proc = subprocess.run(
                [lean, *args],
                cwd=tmp,
                check=False,
                env=env,
                encoding="utf-8",
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            print(proc.stdout, end="", flush=True)
            proc.check_returncode()
            return proc.stdout

        if not re.search(r"version 4\.19\.0,.*commit 6caaee842e94", run("--version")):
            sys.exit("Use the official Lean 4.19.0 release (6caaee842e94).")
        for name in order:
            source = sources[name]
            shutil.copyfile(source, folder / source.name)
            print(f"\n=== {source.name} ===", flush=True)
            audit_output(run("-o", f"{name}.olean", source.name))
        print(f"\nCLEAN_BUILD_OK: {len(order)} Lean modules.", flush=True)
        shutil.copyfile(ROOT / "Audit.lean", folder / "Audit.lean")
        print("\n=== Audit.lean (--trust=0) ===", flush=True)
        audit_output(run("--trust=0", "Audit.lean"), final=True)
        print("AUDIT_OK: 4 endpoints checked. Only standard Lean axioms reported.")


if __name__ == "__main__":
    main()
