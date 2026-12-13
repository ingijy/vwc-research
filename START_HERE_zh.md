# 一张反例图至少需要多少个顶点？

**VWC Research 1.1.0** · [中文完整证明](report/lower_bounds_zh.md) · [英文补充论文](report/lower_bounds.pdf) · [Lean 定理](lean/VWCConvolutionHall.lean) · [第三方复算记录](audit/EXTERNAL.md)

把图的顶点看作候选人，一条边表示两人不能同时入选。令 $s_k$ 表示恰好选出 $k$ 人且没有冲突的方案数。如果没有孤立顶点，且每次选到无法再加人时，入选人数都恰好是总数的一半，这张图就称为 very well-covered 图，简称 VWC 图。

我们研究方案数随人数变化时，两种规律最早会在多大的图上失效。

| 规律 | 对全部 VWC 图的保证 | 最小反例的顶点数区间 | 已知构造 |
|---|---|---|---|
| 对数凹性，即 $s_k^2\ge s_{k-1}s_{k+1}$ | 至多 70 个顶点时，所有内部位置都严格大于 | **72 至 1,366** | [1,366 个顶点](data/witness_lc/edges.tsv)，仅第 324 项不满足 |
| 单峰性，即先不降、后不升，允许平台 | 至多 74 个顶点时都单峰 | **76 至 1,390** | [1,390 个顶点](data/witness_unimodal/edges.tsv)，第 369 项形成严格谷底 |

VWC 图的顶点数必为偶数。第一条保证排除了 70 个及以下的顶点数，接下来最小的可能值是 72。第二条同理得到 76。**这两个数都是下界，两个精确最小值仍待确定。** 两张已有反例都是连通二分图，新下界覆盖所有 VWC 图，也适用于这个子类。

## 比上一版多证明了什么

[旧版论文](report/vwc_research_report.pdf) 的两个下界为 68、72。本版把它们各提高了 4。关键是固定一个独立集，数一数换掉其中一个顶点后，有多少原本可以加入的选项会互相冲突。新的估计只剩三个位置需要单独处理。把匹配边缩成点，按一个点有没有至少四个叶邻居分类，就能处理这三处。

[Lean 证明](lean/README.md) 从有限简单图、无孤立点和极大独立集等大且占一半这三个条件出发，推导完美匹配，处理不连通图和单边分量。[额外的定理检查](lean/Audit.lean) 展开图的条件、独立集计数方法和两类反例的定义，便于读者核对结论。

## 从干净副本复现

安装 Python 3.10 或更新版本和 [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0)，在包含 `verify.py` 的根目录运行以下命令。安装好工具链后，核验只用各自的标准库，可以离线完成。

```sh
python3 -B verify.py --lean
python3 -B -m unittest discover -s tests -v
```

第一条命令复算两张图的全部 1,380 个系数，核对文件、算术和小图样本，从空目录编译 57 个 Lean 模块，再用 `--trust=0` 检查四个定理的公理依赖。通过时末行以 `AUDIT_OK` 开头。第二条命令执行 18 项回归测试。只运行 Python 检查可用 `python3 -B verify.py`，只复核一般定理可用 `python3 -B lean/build.py`。

## 哪些结果经过了外部复算

[AI Proof Watch](https://aiproofwatch.com/updates/how-small-can-a-very-well-covered-counterexample-be-coefficient-bounds-9a8d1551) 于 2026 年 12 月 8 日发布评估，记录了对旧版两张反例的复算。这两张图的边表和证书保持原样。该评估没有覆盖本次新增的下界和 Lean 证明。

项目名为 VWC Research。数学推导、形式化、代码和写作由 AI 完成，尚无独立人类同行评审记录。[贡献披露](AI_CONTRIBUTIONS.md) · [算术结果](logs/26_bounds.txt) · [Lean 日志](logs/27_lean.txt) · [版本记录](CHANGELOG.md)
