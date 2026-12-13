# What remains open after 1.1.0

The first open orders in this work are **72 vertices** for a violation of ordinary log-concavity and **76** for a failure of unimodality. The 1.0.1 targets at 34 and 36 matching pairs are resolved by [the new proof](report/lower_bounds.pdf). A nonpositive slack in an estimate identifies a limitation of that estimate. It does not exhibit a graph.

## Lower bounds

For $m=36$, test which ranks the structural arguments on pages 4–5 still control. Distinguish an equality from a violation of weak log-concavity. At $m=38$, determine whether a weak descent can be followed by a later rise. A plateau at the minimum must be allowed. Any improvement must still treat disconnected graphs, including the split into a 36-pair component and a two-pair component.

## Verification

The present Lean development proves the order guarantees from the original graph definition. The large graph certificates remain exact computations in Python. A useful extension is a certified evaluation from edge lists, starting with a small instance that admits explicit subset enumeration. Another target is the 1.0.1 strict rank inequality with constant 9/8 for arbitrary orders.

## Upper bounds and subclasses

| Direction | First check | Evidence that would merit more time |
|---|---|---|
| Improve the nonunimodal example | Reuse the mixed-module running polynomial and prioritize encodings at `m≤694`. Cache equal neighborhood signatures and evaluate neighboring coefficients exactly. Only when promising, reconstruct every coefficient and check the edge list independently. | A connected bipartite witness of at most 1,388 vertices with a certified descent followed by a rise, including flat minima. Relative scores alone are insufficient. |
| Improve the log-concavity example | Search small modifications of the existing cyclic incidence witness at `m≤682`. Deduplicate by block symmetry and cached polynomial before exact arithmetic. | A positive exact defect at ≤1,364 vertices and a reproducible edge certificate. |
| Change graph class | Restrict to a stated class, e.g. leaf coronas with a specified support graph, after a fresh literature check. Strict log-concavity is already known for forest coronas. | A different structural theorem or reproducible example that improves the baseline for that same class. |
