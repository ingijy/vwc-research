# External reproduction of the two graph certificates

[AI Proof Watch published a technical assessment](https://aiproofwatch.com/updates/how-small-can-a-very-well-covered-counterexample-be-coefficient-bounds-9a8d1551) on 8 December 2026. It dates its machine check to 7 December 2026. The assessment identifies [VWC Research 1.0.1](https://github.com/ingijy/vwc-research/releases/tag/v1.0.1) and links to [the recount code at the original commit](https://github.com/ingijy/vwc-research/blob/60a0a72ce0b0052fbea9fe4ae2a88c1e50d8ed26/vwc_recount.py).

The tracker reports reconstructing the independent-set counts from the edge lists by vertex deletion and decomposition. It records both graphs as connected, bipartite and very well-covered. The counts match all **1,380 coefficients**.

| Graph | Coefficients reproduced | Reproduced failure |
|---|---:|---|
| [1,366 vertices](../data/witness_lc/edges.tsv) | 684 | Log-concavity at index 324 |
| [1,390 vertices](../data/witness_unimodal/edges.tsv) | 696 | Unimodality at index 369 |

The tracker labels technical verification **Partial**. This record covers the two examples. It provides no external review of the general inequality, the new 72 and 76 lower bounds, the Lean formalization or the release software as a whole. No endorsement or human peer review is claimed. The [project's earlier AI audit](README.md) is a separate record.

## Match the exact inputs

The two edge lists and both certificates are byte-for-byte unchanged from commit `60a0a72ce0b0052fbea9fe4ae2a88c1e50d8ed26`. The SHA-256 values below were computed for this release. They identify the files and are independent of the tracker's report.

| Path | SHA-256 |
|---|---|
| `data/witness_lc/edges.tsv` | `8b8bd59250c00158ccf822233cdce485f80a7eea3edb1e2f3b6d7a11b16ce248` |
| `data/witness_lc/certificate.json` | `d86fc65bee9e6d1e7f34df990f80cc5f58cb0b0d8487f022bd6f104f88d01598` |
| `data/witness_unimodal/edges.tsv` | `beac71107a132a4e20d22e31128fb8c604287532841d4bc7ddfc1e8e57dfd2f6` |
| `data/witness_unimodal/certificate.json` | `784388731bf9b74fdcc0be603de2e45b78394f306dc17d9087f6a93a9e3da524` |

With both tags available locally, run the following from the repository root. The first command should exit successfully with no differences. The second recomputes the coefficients in a clean v1.1.0 checkout.

```sh
git diff --exit-code v1.0.1 v1.1.0 -- data/witness_lc data/witness_unimodal
python3 -B vwc_recount.py .
```
