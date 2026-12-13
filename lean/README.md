# Lean proof of the 72 and 76 lower bounds

Start with [`Audit.thresholds`](Audit.lean). It takes a list containing each vertex exactly once, a symmetric loopless adjacency relation, absence of isolated vertices and the requirement that every maximal independent set has half the vertices. Decidable equality and adjacency allow finite enumeration. A maximal independent set blocks every outside vertex. No matching, connectivity, bipartiteness, rank inequality or sample calculation is an input.

The coefficient of rank $k$ is a list length. [`VWCGraphEnum.lean`](VWCGraphEnum.lean) generates all sublists in vertex order. The lemmas `rank_nodup`, `rank_ext` and `rank_covers` establish uniqueness and coverage of independent sets. [`VWCGraphFinal.coefs`](VWCGraphFinal.lean) uses this enumeration.

## Rebuild

Install the [official Lean 4.19.0 toolchain](https://github.com/leanprover/lean4/releases/tag/v4.19.0) (commit `6caaee842e94`). If using elan, `elan toolchain install leanprover/lean4:v4.19.0` is sufficient. From the repository root run

```sh
python3 -B lean/build.py
```

With a standalone distribution, put its `bin` directory on `PATH` or set the `LEAN` environment variable to the full path of the executable. Python 3.10+ uses the standard library. No Mathlib, Lake build or network access is needed once the toolchain is installed.

The driver checks the import graph, rejects placeholder proofs and unexpected dependencies, and compiles all 57 `VWC*.lean` sources in fresh temporary storage. It then checks the separate [statement audit](Audit.lean) with `lean --trust=0`. The last four `#print axioms` reports must name exactly the endpoints below. Any reported dependency outside `propext`, `Classical.choice` and `Quot.sound` fails the build. The source scan is a guard against mistakes. The Lean type checker and the statements themselves are the essential checks.

| Endpoint | Meaning |
|---|---|
| [`VWCConvolutionHall.vwc_bounds`](VWCConvolutionHall.lean) | All interior indices are strictly log-concave through 70 vertices. A weak mode exists through 74 vertices. |
| [`VWCConvolutionHall.rank_bounds`](VWCConvolutionHall.lean) | The same statements using list lengths, including positivity through the degree and vanishing above it. |
| [`VWCConvolutionHall.counterexample_bounds`](VWCConvolutionHall.lean) | Failure of ordinary log-concavity implies at least 72 vertices. Failure of unimodality implies at least 76. |
| [`Audit.thresholds`](Audit.lean) | A direct statement of support, both cutoffs and both failure implications using explicit hypotheses and a filter on sublists. |

## Follow the proof

| Step | Selected files and role |
|---|---|
| Obtain the matching | [Definition and parity](VWCClassification.lean), [neighborhood expansion](VWCBerge.lean), [finite Hall theorem](VWCGraphHall.lean). |
| Count extensions | [Rank counts](VWCRankCount.lean), [edge counts](VWCEdgeCount.lean), [forward swaps](VWCForward.lean), [inverse bound](VWCInverse.lean), [graph assembly](VWCGraphAssembly.lean). |
| At most three leaf neighbors | [Averaging](VWCUniformChoices.lean) and [the first structural case](VWCStructuralA.lean). |
| At least four leaf neighbors | [Leaf structure](VWCLeafShape.lean), [exchanges](VWCGraphFan.lean), [eight disjoint alternatives](VWCGraphPacking.lean) and [construction from the graph](VWCStructuralFan.lean). |
| Prove the inequalities | [Finite arithmetic](VWCArithmetic.lean), [coefficient implications](VWCCoefficients.lean), [connected graphs](VWCGraphComplete.lean). |
| Handle components | [Convolution](VWCConvolution.lean), [component split](VWCConvolutionSplit.lean), [matched graphs](VWCConclusion.lean) and [full definition](VWCConvolutionHall.lean). |

The [recorded build](../logs/27_lean.txt) covers the general theorem. The two large witnesses have separate exact Python checks. This distribution makes no claim of a Lean proof of their 1,380 numerical coefficients or of every statement in the earlier paper.
