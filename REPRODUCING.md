# Reproducing the evidence

The witness checks need CPython 3.10 or later and its standard library. `.python-version` pins the tested interpreter. `.gitattributes` preserves the file bytes under Windows line-ending settings. The recorded reference environment used CPython 3.12.16, pdfTeX 1.40.26 (TeX Live 2025/dev/Debian) for the manuscript and Z3 4.13.3 for optional arithmetic checks. The search scripts use arbitrary-precision integers for the final tests. Floating-point scores help choose candidates. Exact witness checks do not depend on reproducing those shortlists.

## Verification

```sh
python3 -B verify.py
python3 -B -m unittest discover -s tests -v
```

To run the standalone edge reader against the extracted directory, use `python3 -B vwc_recount.py .`. Its two inputs are the labeled graphs; claimed vectors are used after recounting. To re-export the eight final witness files in a temporary directory and compare their bytes, use `python3 -B src/make_witnesses.py --check`. A history of all three calculations, the numerical checks and small-graph controls is in `logs/`. The archive has one `research_vwc/` directory. A clean clone has the project files at its root.

The optional `python3 src/check_smt.py` needs the Z3 shared library discoverable by the operating system. A separately installed `z3 src/bound_arithmetic.smt2` is an alternative. Four `unsat` lines are expected. These are algebraic implications only. Lean is not a dependency of this project.

## Typesetting

From a copy of `report/`, run the following using a standard TeX Live installation with `lmodern`, `microtype`, `geometry`, `amsmath`, `amssymb`, `booktabs`, `tabularx`, `array`, `xcolor`, `fancyhdr` and `hyperref`.

```sh
pdflatex -interaction=nonstopmode -halt-on-error research_report.tex
pdflatex -interaction=nonstopmode -halt-on-error research_report.tex
```

`witness_values.tex` must be beside the main source. Output is `research_report.pdf`, five pages. TeX distributions, fonts and timestamps can change PDF bytes. For the distributed PDF use the supplied SHA-256 manifest. `logs/21_report_build.txt` describes the earlier frozen edition; editorial changes and publication checks for this edition are listed in the changelog.

## Reproducing the discovery runs

```sh
python3 src/rank_blocks.py
python3 src/search_nearby.py
python3 src/rank_gates.py
python3 src/search_rectangles.py
python3 src/search_gadgets.py
python3 src/search_staircases.py
python3 src/check_amplitude.py
python3 src/search_distributed.py
python3 src/rank_modules.py
python3 src/search_module_lc.py
python3 src/rank_incidence.py
python3 src/search_incidence.py
python3 src/search_mixed.py
python3 src/search_local.py
```

Discovery scripts regenerate the corresponding tables under `data`. Run them in a second extracted copy if preserving the original archive byte for byte. Floating-point scores are for navigation only. Checking the final results requires none of those scores. The graph-level lower-bound proof has not been compiled in Lean 4 or checked with Comparator. No such toolchain was installed. Z3 checks the specified arithmetic implications only.

