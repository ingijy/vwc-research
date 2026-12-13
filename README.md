# How small can a very well-covered counterexample be?

**VWC Research 1.1.0** · [Proof in English](report/lower_bounds.pdf) · [中文说明](START_HERE_zh.md) · [Lean proof](lean/README.md) · [Reproduce the results](REPRODUCING.md) · [Third-party check](audit/EXTERNAL.md)

In a very well-covered (VWC) graph there are no isolated vertices and every inclusion-maximal independent set contains half the vertices. Let $s_k$ count independent sets of size $k$. How many vertices does it take for this sequence to lose log-concavity or unimodality?

| Property that fails | Smallest possible order, bounded by this work | What Lean proves for every VWC graph | Explicit example from v1.0.1 |
|---|---|---|---|
| Log-concavity | **72 to 1,366** | Strict log-concavity through 70 vertices | [1,366 vertices](data/witness_lc/edges.tsv), failure only at rank 324 |
| Unimodality | **76 to 1,390** | Unimodality through 74 vertices, allowing ties | [1,390 vertices](data/witness_unimodal/edges.tsv), strict valley at rank 369 |

Both minima remain open. Every VWC graph has even order, so 72 and 76 are the first orders left open by the respective guarantees. The lower bounds apply even to disconnected and nonbipartite graphs. Both explicit examples are connected and bipartite.

## What changed in 1.1.0

The [previous paper](report/vwc_research_report.pdf) gave lower bounds of 68 and 72 vertices. The [new proof](report/lower_bounds.pdf) counts how exchanging one selected vertex changes the available extensions of an independent set. At three ranks the basic estimate falls short. Splitting the graph according to how many leaf neighbors a contracted matching pair has closes those cases. The [editable source](report/lower_bounds.tex) and [Chinese proof](report/lower_bounds_zh.md) give the details.

[`VWCConvolutionHall.lean`](lean/VWCConvolutionHall.lean) derives a perfect matching from the [VWC definition](lean/VWCClassification.lean) and proves the general bounds. [`Audit.lean`](lean/Audit.lean) writes out the graph hypotheses, the coefficient filter and the two failures in one theorem. This lets a reader inspect exactly what the checker proves.

[AI Proof Watch](https://aiproofwatch.com/updates/how-small-can-a-very-well-covered-counterexample-be-coefficient-bounds-9a8d1551) reports reproducing all 1,380 coefficients from the two v1.0.1 edge lists. Its assessment covers those examples. The new lower bounds and Lean proof are project checks, outside the scope of that assessment. [Evidence and exact file hashes](audit/EXTERNAL.md)

## Reproduce the results

From a clean checkout or extracted release, use Python 3.10+ and [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0). The proof uses only Lean's standard library. Once installed, both checks run offline.

```sh
python3 -B verify.py --lean
python3 -B -m unittest discover -s tests -v
```

The first command verifies the file manifest, rebuilds and recounts both graphs, checks the arithmetic, compiles 57 Lean modules in a fresh directory and checks four theorem statements with `--trust=0`. It ends with `AUDIT_OK`. The second runs 18 regression tests. [Lean build log](logs/27_lean.txt) · [Arithmetic log](logs/26_bounds.txt)

For Python checks alone, run `python3 -B verify.py`. For just the general proof, run `python3 -B lean/build.py`. The [reproduction guide](REPRODUCING.md) includes the archive command and toolchain setup.

## Inspect the evidence

| Evidence | Where to start |
|---|---|
| Log-concavity | The [certificate](data/witness_lc/certificate.json) for the 66,095-edge graph has 684 coefficients. They are still unimodal with a unique maximum at 377. |
| Unimodality | The [certificate](data/witness_unimodal/certificate.json) for the 85,935-edge graph has 696 coefficients. The sequence falls from rank 368 to 369 and rises at 370. |
| Three counting methods | [Lower blocks](src/construction.py), [upper centers](src/verify_edges.py) and [vertex deletion](vwc_recount.py). The last two start from edge lists. |
| General proof | [Statement and module guide](lean/README.md), [three critical ranks](lean/VWCArithmetic.lean) and [independent Python arithmetic](src/check_vwc_bounds.py). |
| Research history | [Search ledger](notes/experiments.md), [earlier work](NOVELTY.md), [original AI audit](audit/README.md), [changelog](CHANGELOG.md) and [open questions](OPEN_PROBLEMS.md). |

## Citation and feedback

VWC Research is a project name. AI performed the mathematical research, formalization, programming and writing. No independent human peer review is documented. [AI contributions](AI_CONTRIBUTIONS.md) · [Citation metadata](CITATION.cff) · [Reuse terms](RIGHTS.md)

For a correction, please include the version, graph hypotheses and equation or theorem name. For a numerical discrepancy, include the graph, coefficient index, observed integer and command that reproduced it.
