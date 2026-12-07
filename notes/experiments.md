# Experiment ledger

The scripts use deterministic integer arithmetic for coefficient tests. Floating-point activities, logarithms and variance estimates rank or shortlist candidates in the explicitly marked runs. They cannot certify a sign, exclude an order, or establish minimality. Candidate totals below count parameter encodings, with possible overlaps and isomorphisms across and within searches.

| Run | Experiment | Exact scope and outcome |
|---|---|---|
| 01 | Rank small chains of weighted bicliques using the heights and slopes of two summands | Discovery-only estimates favoured a single block of size four at unit activity. They reproduced the scale of the earlier construction. |
| 02 | Full two-layer join with a few lower block sizes changed | 2,079 complete coefficient vectors, for $685\le m\le705$. Reproduced the published first log-concavity failure at 694 and strict dip at 704 within this box. |
| 03 | Rank gate classes with private singleton neighbours | No ranked design surpassed the unmodified benchmark in that family at unit activity. A neighbourhood shared by a whole group gave a different search direction. |
| 04 | Delete one rectangle of relations in the block incidence graph | 8,960 complete coefficient vectors, $689\le m\le704$. Found $m=693$, $k=353$ for log-concavity. No strict valley in this parameter box. Concretely, one exceptional upper centre was made adjacent to seven of 122 lower blocks at $b=205$. |
| 05 | Insert small series-parallel preorder gadgets on either side of a complete join | 361,728 parameter encodings. Coefficients tested at internal positions in a window from just below $m/2$ to just above $0.55m$. The smallest successes in that window matched the two literature benchmarks. |
| 06 | Two nested or disjoint missing rectangles | 548,000 encodings over $697\le m\le704$. Searched a window of 17 potential valley indices around $0.53m$. The first strict dip in that window occurred at 704. |
| 07 | Allow an artificial scalar multiplier of one phase | Computed rational intervals for the multiplier which would create a strict dip at exact indices. Decimal displays are summaries of the intervals. Arbitrary multipliers do not in general arise from graphs. The intervals motivated distributing exceptional centres across many groups. |
| 08 | Give single exceptional centres disjoint lower neighbourhoods of two sizes | 7,275 shortlisted encodings, exact consecutive differences in a 15-index window. At $m=696$, five exceptional centres with two-block neighbourhoods and twenty with four-block neighbourhoods gave a valley at 369. Its complete graph and coefficient checks were run before the smaller final witness was selected. |
| 09–10 | Rank repeated modules and scan a single repeated exceptional-centre type | 8,415 full coefficient vectors in run 10. The first log-concavity failure in that scan was $m=686$, $k=341$. |
| 11–12 | Rank cyclic local neighbourhoods, then scan repetitions by integer polynomial updates | Run 11 used seed 731019 and 6,804 score rows. Run 12 selected 22 designs, evaluated 12,584 complete vectors, and found the 1,366-vertex witness at $m=683$. |
| 13–14 | Export and replay first deliverable pair | Intermediate logs refer to $m=683,696$. All coefficients were independently matched. The exact specification for the second graph is given in the run 08 row and its log. |
| 15 | Mix cyclic modules and simple disjoint neighbourhoods | 2,660 shortlisted complete vectors, $686\le m\le695$. Four encodings gave strict dips at 695. The first forms the 1,390-vertex final witness. |
| 16 | Check arithmetic and small graphs | All isomorphism classes of simple graphs of orders 2, 4 and 6 were generated as permutation orbits of edge masks. There were 1, 3 and 8 VWC classes respectively, determined by checking every maximal independent set. Tested the graph counting identities directly and the small-rank arithmetic separately. |
| 17 | Vary three upper neighbourhoods on up to eight lower blocks | Classified 1,001 local polynomial signatures. Tested 74,844 shortlisted exact modifications at the specified indices. No strict dip in the scanned window. |
| 18–20 | Export both final graphs, verify independently, check arithmetic with Z3 | Complete vectors of lengths 684 and 696 match the independent edge reader. Z3 4.13.3 returns four UNSAT results for negations of the algebraic side conditions. |
| 21–22 | Build the English manuscript and independently test controls | Five-page PDF. Three small constructed graphs were also counted by enumerating all vertex subsets, including all $2^{18}$ subsets of one example. The two published McBee parameter triples gave the published failure and dip indices. |

## What each negative result means

### Version 1.0 replay of the five full-vector searches

The final columns added in v1.0 record nonunimodality whenever a rise follows a fall, even across equal terms. A reported valley end is the last index of the minimum plateau before the rise. Historical strict-dip columns retain their meaning. The counts below are parameter encodings and may include isomorphic graphs.

| Run | Full vectors | Nonunimodal | With a strict dip |
|---|---:|---:|---:|
| 02, nearby joins | 2,079 | 1 | 1 |
| 04, rectangles | 8,960 | 0 | 0 |
| 10, repeated modules | 8,415 | 0 | 0 |
| 12, cyclic incidences | 12,584 | 0 | 0 |
| 15, mixed modules | 2,660 | 4 | 4 |
| Total | 34,698 | 5 | 5 |

All fourteen discovery commands were rerun for v1.0. Runs 05, 06, 08 and 17 explicitly test strict dips in bounded windows. In particular, their negative results are local to the indicated indices and the shortlisted candidates. Runs 13 and 14 document the earlier 696-pair intermediate witness. Runs 18 and 19 describe the final pair. Log 23 is the clean run of the v1.0 release verifier.

A parameter box for this construction contains only graphs built from balanced bicliques and matched upper pairs. Some programs test every coefficient in a polynomial. Other programs test a specified window of indices, or use a height filter before running an integer check. Absence of a detected example in the latter searches does not exclude a plateau followed by an increase, or a valley outside the window. The final nonunimodality witness has a strict valley, and both final certificates additionally check weak unimodality with plateaus allowed.

The largest computation avoided exhaustive enumeration of all $2^{1390}$ vertex subsets by conditioning on centres. In the independent reconstruction, the first witness uses nine components with nine special centres each, giving $9\cdot2^9=4608$ local upper-subset cases. The second uses three components with six centres each, sixteen with one, and twenty lower blocks by themselves, giving $3\cdot2^6+16\cdot2+20=244$. This compresses exact sums. It imposes no sample-size assumption.

The constant in the uniform bound comes from allowing only the range $q\le D\le2q$ and controlling the two-step extension count. Its strictness uses structural information. Getting past the central indices when $m=34$ would require another quantitative constraint beyond that bound. For the upper bounds, the cost of changing the relative weights while maintaining a strict integer valley limits the present constructions.
