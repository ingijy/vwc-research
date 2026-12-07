# How small can a very well-covered counterexample be?

**VWC Research · public edition 1.0.1 · prepared 7 December 2026**

A very well-covered graph has no isolated vertices and every inclusion-maximal independent set has exactly half the vertices. Write its order as `2m` and let `s[k]` count the independent sets of size `k`. Baker had already disproved the general conjectures in 2026. This project asks how small a counterexample can be. It supplies a uniform theorem for the full class and two smaller connected bipartite examples. Both exact minima are open. [English paper](report/vwc_research_report.pdf) · [LaTeX source](report/research_report.tex) · [中文说明](START_HERE_zh.md)

| Property violated | Proven order range for the smallest counterexample | Explicit witness | Comparison with McBee, Table 1 |
|---|---:|---|---|
| Log-concavity, `s[k]² ≥ s[k−1]s[k+1]` | 68–1,366 | 1,366 vertices, 66,095 edges. Fails only at 324. Still unimodal, unique peak 377. | 1,388 → 1,366, a reduction of 22 vertices |
| Unimodality, with ties allowed | 72–1,390 | 1,390 vertices, 85,935 edges. `s[368] > s[369] < s[370]`. Peaks 367 and 370, global peak 367. Log-concavity fails at 368 and 369. | 1,408 → 1,390, a reduction of 18 vertices |

For every internal rank `1 ≤ k < m`, the paper proves the strict inequality

$$\frac{s_{k-1}s_{k+1}}{s_k^2}<\frac98\frac{k(m-k)}{(k+1)(m-k+1)}.$$

Counting ordered one- and two-vertex extensions along a perfect matching gives the bound. The equality argument uses exchanges between matching pairs. All graphs in the class are strictly log-concave through `m = 33` and unimodal through `m = 35`, including disconnected and non-bipartite graphs. Paper pp. 2–3 give the proof. The first and last eight internal ranks are strictly log-concave for every order. [Prior work and novelty](NOVELTY.md)

## Verify in a clean extraction or clone

Python ≥3.10, standard library, no network, package installation or GPU. Run from this directory. Tested on CPython 3.12.16.

```sh
python3 -B verify.py
python3 -B -m unittest discover -s tests -v
```

On Windows replace `python3` with `py -3`. The first command checks the complete manifest, the roles and properties of the two graphs, all 1,380 coefficients, 17 printed values, the generation of the two graphs and small-graph controls. Its final line reads `PASS: both witness claims, all 1380 coefficients and the release controls.` The second runs 12 regression tests. For an independent computation from the **release asset ZIP** without unpacking it, an extracted copy of the verifier can also run `python3 -B vwc_recount.py ../VWC_Public_1.0.1.zip`. The platform-generated source ZIP may use a different top directory. Extract that ZIP and run the first command. The archive verifier expects `research_vwc/`.

| What to inspect | Files and interpretation |
|---|---|
| Labeled graphs | [Log-concavity edge list](data/witness_lc/edges.tsv) · [Unimodality edge list](data/witness_unimodal/edges.tsv). Simple undirected edges, one tab-separated pair per line, **no header**, zero-based vertices. Each directory also contains `vertices.txt`, `specification.json` and `certificate.json`. |
| Integer evidence | [LC certificate](data/witness_lc/certificate.json) · [Unimodality certificate](data/witness_unimodal/certificate.json). Decimal integer coefficients in ascending degree, indexed starting at zero. Use arbitrary-precision software. Relative margins printed in the paper are integer floors after scaling by 10¹². |
| Distinct counts | [Lower-block construction](src/construction.py) · [Upper-centre enumeration from edges](src/verify_edges.py) · [Vertex deletion from edges](vwc_recount.py). The last evaluator recovers all coefficients as the base-`2^(n+1)` digits of an exact integer. It imports none of the construction or search code. |
| Experiment coverage | [Run ledger and negative results](notes/experiments.md) · [Commands and environment](REPRODUCING.md) · [Historical stdout](logs/). Five scans computed 34,698 full coefficient vectors. Shortlists and index windows are labeled. |
| Review and history | [Independent AI audit, English guide](audit/README.md) · [Original audit in Chinese](audit/independent_ai_review_zh.md) · [Changes](CHANGELOG.md) · [AI contribution record](AI_CONTRIBUTIONS.md). |

## Citation and feedback

Cite by title, version and the exact public release identifier or commit used. The [citation file](CITATION.cff) describes the reproducibility package. The project label identifies the artifact. The commissioning party reports that AI performed all research stages. No human mathematical authorship or independent human peer review is documented. The proof is written mathematics; the certificate checks are executable. [Reuse terms](RIGHTS.md) · [Open problems](OPEN_PROBLEMS.md)

A proof objection is easiest to check when it identifies the displayed equation and graph hypotheses. For a numerical discrepancy include the role of the graph, the coefficient index, your independent computation, Python version and release hash. Public issue reports can refer to these identifiers without personal details.
