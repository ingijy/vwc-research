# Changelog

## 1.1.0 · 14 December 2026 (Singapore)

- Raised the bounds on the smallest possible orders from 68 to 72 for failure of log-concavity and from 72 to 76 for failure of unimodality. The [addendum](report/lower_bounds.pdf) and [Chinese proof](report/lower_bounds_zh.md) explain the exchange estimate and the three exceptional ranks.
- Added 57 Lean 4.19.0 modules deriving the results from the VWC definition, a separate statement audit and a clean build driver. Use `python3 -B verify.py --lean` to run the full verification.
- Added exact checks of the new arithmetic, 2,846 labeled fixed-matching examples without a single-edge component and six new regression tests. The full suite now has 18 tests. A [read-only workflow](.github/workflows/verify.yml) replays the checks on pushes and pull requests to main.
- Documented [AI Proof Watch’s recount](audit/EXTERNAL.md) of all 1,380 coefficients in the two earlier examples. The two witness directories, old paper, original TeX and historical logs retain their previous bytes. The new theorem has a project-run Lean check. Independent human peer review remains outstanding.

## 1.0.1 · public edition prepared 7 December 2026

- Added a publication manuscript with AI disclosure on pages 1 and 5, editable sources, a dated priority comparison, citation metadata, independent audit materials, replication instructions and open research questions.
- Applied the commissioning party’s approved reuse terms: Apache-2.0 for project software, CC BY 4.0 for project text, and CC0 1.0 for graph data and numerical outputs, within the distributor’s authority.
- Updated the reader guides to distinguish graph certificates, the general theorem, code replay and human peer review. The two final witnesses, all 21 data files, the mathematical argument, search code and acceptance tests come from frozen v1.0.
- Preserved all 25 v1.0 logs. In the public copy of the TeX build log only, 75 instances of one local font-map path are abbreviated for privacy, and the header records that change. The original is recoverable from the frozen archive. The newer packaging checks have their own log.
- The version number describes the editorial and distribution changes. A date in these files records preparation. A public release and a DOI have their own dates and identifiers when issued.

## 1.0 · frozen 7 December 2026

Role-specific witness checks, certificate and manifest validation, third edge recount, 12 regression tests and plateau-aware full-vector scans. Both final graphs and the general bounds survived independent AI audit. Frozen ZIP SHA-256 `6a0b4046c08c36b20c90a031c32f594f8f9baa3fbf6e75b89e8f63dc3eb064a5`. Frozen manuscript in that ZIP `b77e713829bcea9ad8dfba30614a976637d8da511b50136c8e66d94a64f84b76`.

## Original research snapshot · prior to 1.0

The initial 76-file archive contains the original manuscript, discovery programs, intermediate failures, exact final witnesses and logs. SHA-256 `72bcb646f4c8aa2200e6867d07afdb6364abacb138d5f43cdae72c8a80b296dc`. Logs 13–14 concern the earlier 696-pair second witness. Logs 18–19 concern the final 695-pair second witness. A separate original archive and the independent review have been preserved by the release operator.
