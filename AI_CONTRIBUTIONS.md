# Research provenance and AI involvement

The commissioning party confirmed on 7 December 2026 that AI performed **all** the research. The party commissioned the work, requested publication preparation and controls release decisions. They claim no personal mathematical contribution. “VWC Research” is the name of the project. It identifies neither a person nor an academic institution. This record claims no institutional sponsorship or human reviewer.

| Stage | Attribution and surviving evidence |
|---|---|
| Topic and prior art | AI selected the extremal problem and surveyed candidate problems. The selection notes, primary references and dated literature update are included. |
| Mathematics | AI derived the matching-extension bound and strictness argument, and developed the exceptional-centre constructions building on McBee. The paper contains the derivations and labeled parameters. |
| Software and experiments | AI wrote and ran the construction, search programs, exact evaluators and controls. The deterministic inputs, edge lists, integer certificates, bounded search ledger and stdout survive. Human experiments are not documented. |
| Writing | AI wrote the manuscript and documentation. ChatGPT/Codex prepared the release code, attribution and public edition. |
| Verification and review | A separate AI audit of the original archive checked the written proof and recomputed the witnesses. The audit found shortcomings in the old acceptance checks. v1.0 added role-specific tests, manifest checks and plateau-aware full-vector scans. ChatGPT/Codex participated in the recount and release checks. The three calculations are methodologically distinct; agreement does not count as three independent human reviews. |

The original archive does not establish the model version for each discovery step or the independence of model providers. No model-by-model allocation, full session transcript, anonymous human researcher or external endorsement is asserted. The mathematical argument is available for criticism. No independent human peer review is documented.

## Version 1.1.0

AI developed the exchange estimate and its two structural cases, wrote the Lean formalization and arithmetic checks, and prepared the [English addendum](report/lower_bounds.pdf) and [Chinese proof](report/lower_bounds_zh.md). ChatGPT/Codex rebuilt the 57 proof modules from source, added a separate statement check, ran the Python tests and prepared the release at the commissioning party’s request. The project uses Lean 4.19.0 and its standard library. It imports no other project’s Lean code.

The [external record](audit/EXTERNAL.md) updates the information available when 1.0.1 was prepared. AI Proof Watch reports a recount of the earlier concrete examples. The general bounds in 1.1.0 have a project-run Lean check. The original paper’s separate universal 9/8 statement remains a written result. These records carry no claim of human mathematical authorship, external review of the new proof or institutional endorsement.
