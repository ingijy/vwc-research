# Reproducing the evidence

The witness checks need CPython 3.10 or later and its standard library. `.python-version` pins the tested interpreter. `.gitattributes` preserves the file bytes under Windows line-ending settings. The recorded reference environment used CPython 3.12.16, pdfTeX 1.40.26 (TeX Live 2025/dev/Debian) for the manuscript and Z3 4.13.3 for optional arithmetic checks. The search scripts use arbitrary-precision integers for the final tests. Floating-point scores help choose candidates. Exact witness checks do not depend on reproducing those shortlists.

## Full verification for 1.1.0

Use a clean checkout or extract the attached `VWC_Public_1.1.0.zip`. Keep extra files outside the project because the verifier checks the exact file set. To check the downloaded files from a directory containing the release assets, use `sha256sum -c SHA256SUMS`. That external manifest identifies the attached PDF and ZIP. The separate manifest **inside** the project covers the source tree.

Install [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0), commit `6caaee842e94`. With elan, use `elan toolchain install leanprover/lean4:v4.19.0`. A standalone `lean` binary on PATH or the `LEAN` environment variable also works. Run from the root of the extracted project.

```sh
python3 -B verify.py --lean
python3 -B -m unittest discover -s tests -v
```

Look for `AUDIT_OK` and 18 successful tests. The [Lean driver](lean/build.py) rebuilds the proof from the sources in an empty temporary directory. The [proof guide](lean/README.md) describes the four endpoints, their assumptions and the axiom checks. Compare the [Lean output](logs/27_lean.txt) with your run. The platform string may differ.

The [GitHub Actions workflow](.github/workflows/verify.yml) uses Ubuntu 24.04 and verifies the Linux Lean archive by SHA-256 before extracting it. The full replay has no write access to the repository.

## Smaller checks

- `python3 -B lean/build.py` checks the general theorem only.
- `python3 -B verify.py` runs all Python checks and explicitly reports that Lean was skipped.
- `python3 -B src/check_vwc_bounds.py` checks 561 base log-concavity positions, 306 base no-rise positions, the exceptional ranks within the extended ranges of 595 and 324, and the [small-graph controls](logs/26_bounds.txt). The 2,846 samples use a fixed labeled matching and exclude isolated edge components. These tests do not enumerate all graphs through order 74.
- `python3 -B vwc_recount.py ../VWC_Public_1.1.0.zip` reads the release ZIP without extracting the graph data. Adjust the path if necessary. The GitHub-generated source ZIP has a different root name and should be extracted first.

To run the standalone edge reader against the extracted directory, use `python3 -B vwc_recount.py .`. It reads the two labeled graphs and consults the claimed vectors after recounting. To re-export the eight final witness files in a temporary directory and compare their bytes, use `python3 -B src/make_witnesses.py --check`. A history of all three calculations, the numerical checks and small-graph controls is in `logs/`. The archive has one `research_vwc/` directory. A clean clone has the project files at its root.

The optional `python3 src/check_smt.py` needs the Z3 shared library discoverable by the operating system. A separately installed `z3 src/bound_arithmetic.smt2` is an alternative. Four `unsat` lines are expected. These are algebraic implications only. These checks belong to the earlier inequality and are optional for the new proof.

## Typesetting

From a copy of `report/` outside the repository, run the following using a standard TeX Live installation with `lmodern`, `microtype`, `geometry`, `amsmath`, `amssymb`, `booktabs`, `tabularx`, `array`, `xcolor`, `fancyhdr` and `hyperref`.

```sh
pdflatex -interaction=nonstopmode -halt-on-error lower_bounds.tex
pdflatex -interaction=nonstopmode -halt-on-error lower_bounds.tex
pdflatex -interaction=nonstopmode -halt-on-error research_report.tex
pdflatex -interaction=nonstopmode -halt-on-error research_report.tex
```

The new output is `lower_bounds.pdf`, six pages. The previous paper needs `witness_values.tex` beside its main source and generates `research_report.pdf`, five pages. That historical PDF is distributed as `vwc_research_report.pdf`. TeX distributions, fonts and timestamps can change PDF bytes. For the distributed PDF use the supplied SHA-256 manifest. `logs/21_report_build.txt` describes the earlier frozen edition; editorial changes and publication checks for this edition are listed in the changelog.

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

Discovery scripts regenerate the corresponding tables under `data`. Run them in a second extracted copy if preserving the original archive byte for byte. Floating-point scores are for navigation only. Checking the final results requires none of those scores. The Lean proof uses none of the discovery scripts or Z3 results. No separate Comparator check is claimed.

