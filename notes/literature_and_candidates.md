# 文献核查与候选问题池

核查日期为 2026 年 12 月 7 日，使用新加坡日期。题目状态取自原文、版本、作者或实现者的材料。下表同时记录可计算性、困难及本轮取舍。对与目标无关的著名猜想不作全局状态判定。

| 候选及精确范围 | 找到的状态证据 | 可尝试的突破路径与取舍 |
|---|---|---|
| VWC 图发生对数凹性或单峰性失败的最小独立数 | McBee 在 §3 明确留下两个最小值，文中给出 694 和 704 的二分图，作者仓库首页也给出这两个上界、严格对数凹通过 7。旧猜想已有反例。 | 匹配控制任意独立集的局部扩充数，给出可证明的下界。带叶子的顶点与完全二分块可压缩成小型关联问题，给出可验证的上界。本轮主攻。 [原文](https://hub.valency.io/works/W_vp7gse3f) · [作者现行仓库](https://github.com/coracle-us/conjectures) |
| TxGraffiti 猜想 3，正度正则图是否总有 $i(G)\le\mu^*(G)$ | 2025 年综述称之为开放问题。后来的公开仓库给出 50 点三正则反例、边表、独立支配集证书和 LRAT 下界核查说明。 | 对新反例的优先权没有可争取的余地。相关的 239 类布尔公式表是否完整是不同的问题，原作者明示尚待解决，可按子句图同构类分类，完整性证书代价较高。 [综述 §2.3](https://arxiv.org/html/2507.17780v1) · [反例与后续普查](https://github.com/andrewbutz22-cosmic/cubic-domination-counterexamples) |
| Graffiti.pc 66，诱导森林大小的下界 | 维护者说明原表曾用至 10 个顶点的所有连通图筛选，页面更新于 2026 年 12 月 2 日。另有针对 66 的公开反例报告，讨论补图度数的众数定义。 | 从度数集中的稠密图族出发可以复现，但原题不再适合作为首次反驳。动态主页未读出的条目不作状态认定。 [维护页](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) · [Bhattacharjee 的公开报告](https://hub.valency.io/works/W_ycn3mbfd) |
| Ilić 问题 3.5 的第二问，简单连通图 $F$ 的线图是否总满足 $R(L(F))>|E(F)|/4$ | 原文 12 月 3 日提出。trureturing 已发布与原始量词对应的否定定理和 Lean 源码。 | 可以按原图的度数类型组织边对，并对平方根作有理界。已有可查的反驳材料，本轮不作原创目标。同段求所有无爪图下确界的第一问是另一道题。 [原文](https://arxiv.org/abs/2612.04870) · [形式化记录](https://www.trureturing.org/research/ilic-2026-problem-35-simple-line-randic/) |
| Gao–Kitaev–Li–Li，可分排列中 14 类网格模式的计数分布 | 原文结论明确列出未枚举的 14 类。后续 AI 仓库已经发布覆盖这些掩码的系数递推，列出逐类的阴影坐标和源版本。 | 可按直和及斜和分解来数，尤其四角阴影可限制出现位置。由于已有递推，未将方程重推作为解决原题。更简单的闭式是不同的目标。 [论文 §5](https://arxiv.org/pdf/2610.08865) · [后续递推记录](https://the-omega-institute.github.io/trureturing-mdbook/Problems/gao-kitaev-li-li-2026-separable-mesh-distributions.html) |
| 拟阵基序列的对称交换，限定 split matroid | Bai 和 Zhang 的新预印本声称证明了相同多重并集的任意长度基序列在该类中可互达，推广先前的基对情形。 | 小实例的交换图连通性可用 BFS 精确核查，但不能据此重新主张该子类的首次证明。其他拟阵类须另查。 [新预印本](https://arxiv.org/abs/2612.05473) · [正则拟阵的基对结果](https://arxiv.org/abs/2311.07130) |
| 有限群中重排非单位元子集，使非空前缀乘积互异 | Kuang–Wang 对足够大的阿贝尔群子集给出正面结果，12 月的后续预印本覆盖任意有限群中足够大的子集。另有针对小阶阿贝尔群的公开计算记录。 | 小规模可按自同构轨道取子集，再对前缀乘积回溯。子集大小与群阶是两个不同参数，已有渐近结果和小阶排查降低了直接穷举的收益。 [阿贝尔情形](https://arxiv.org/abs/2610.34424) · [有限群后续](https://arxiv.org/abs/2612.02209) · [已有小阶计算记录](https://aixiv.online/problems/alspach-liversidge-conjecture) |

## 主问题的来源链

1. Levit–Mandrescu 的早期论文给出了猜想背景和部分正面结果。此前文献中的小独立数正面范围和冠图骨架的独立数限制要分开，冠图的独立数等于骨架顶点数，两种尺度不能混用。[2004 年原文](https://arxiv.org/abs/math/0411239) · [McBee 引言及参考文献](https://hub.valency.io/works/W_vp7gse3f)
2. 一条容易误读的记录是 Hoang、Levit、Mandrescu、Pham 的早期预印本摘要，它声称解决一般情形。期刊版本的摘要给出同时依赖 $p,n,\alpha$ 的附加条件。作者版本、期刊版和已公开的反例应一起读。它不构成本轮范围的优先权证据。[预印本版本入口](https://arxiv.org/abs/2409.00827) · [期刊 DOI](https://doi.org/10.1016/j.disc.2026.115109)
3. Baker 在 2026 年 7 月公开了 4,074 顶点冠图。McBee 的带证书例子随后把二分图的两个已报道规模降至 1,388 和 1,408 顶点，并提出最小问题。本轮实际重新计算了后两者，不声称独立重跑过 Baker 的程序或他人的 Lean 项目。[公开时间线](https://aiproofwatch.com/problems/very-well-covered-independence-unimodality) · [McBee 原稿 PDF](https://hexagonmath.org/pdf/2611.01250v1) · [作者代码](https://github.com/coracle-us/conjectures)
4. Favaron 的完美匹配刻画是通用下界所用的图论输入。Brennan–Morey 的定理 2.3 也明确叙述该刻画。Michael–Traves 等早已用相邻层的包含关系作双计数。本轮的证明把一层和两层的扩充数同时约束，另证严格等号不可能。已有的双计数方法本身不作原创认领。[Favaron](https://doi.org/10.1016/0012-365X(82)90215-1) · [Brennan–Morey](https://doi.org/10.1007/s10801-025-01495-3) · [早期独立序列论文](https://www.usna.edu/Users/math/traves/_files/documents/GC_June21.pdf)
5. 特殊类可能有任意阶的强定理。例如森林冠图已获得严格对数凹结论，适用对象与本轮针对所有 VWC 图的统一秩界不同。[Levit，森林冠图](https://arxiv.org/abs/2610.41102)

## 复查优先权的查询记录

以下列出实际使用过的关键词组合。搜索包括期刊、预印本、作者 GitHub、AI 成果记录、公开数学讨论的索引结果。数字组合单独搜索很容易命中无关编号，只有可对应定义和参数的记录才用作证据。

| 检索方向 | 代表词组 | 结果与覆盖边界 |
|---|---|---|
| 基准结果与后续引用 | “very well-covered” “minimum” “McBee” independence polynomial；“very well-covered” “smallest counterexample” “694” “704” | 命中作者正文、源码仓库、MathWorld 和研究跟踪页。McBee §3 原文明确保留最小值问题。引用索引并非即时或完备。 |
| 通用下界的先例 | “very well-covered” “at most 33” “at most 35”；“Kantorovich” “9/8” independence sequence；pure balanced simplicial complex binary projections；flag counting well-covered graphs | 找到经典单步计数、条件性正面结果、拟阵的超对数凹性，以及已知的 $\alpha\le7$ 严格对数凹普查。没有找到对 VWC 类的式 (1) 或相同的两个阈值。 |
| 两张最终见证 | “1390” “1366” independence polynomial very well-covered；“695” “683” bipartite nonunimodal；partial joins、minimum order、log-concavity | 没有找到能与任一图、同样或更小的上述文献上界改进相对应的公开结果。重复核对作者维护的仓库介绍及公开研究跟踪页。 |
| AI 与讨论结果 | site:github.com、site:trureturing.org、site:aixiv.online、site:mathoverflow.net、site:hexagonmath.org，加 very well-covered、minimum、683、695 | 有前人成果和已形式化的一般反例，未找到覆盖本轮定理或两张新图的记录。没有逐个审计搜索引擎未索引的仓库。 |

Google DeepMind Formal Conjectures 和 Epoch LeanOpenProblems 用于检查可能的形式化入口。其仓库性质不足以证明某个问题仍然开放。House of Graphs 的公开首页在文本入口只返回需要 JavaScript 的提示。两张最终图按构造产生，未声称数据库中不存在同构图。Erdős Problems 主站的本次文本读取受限，另查了社区维护的 GitHub 数据库。[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) · [LeanOpenProblems](https://github.com/epoch-research/LeanOpenProblems) · [House of Graphs](https://houseofgraphs.org/) · [Erdős Problems 社区数据库](https://github.com/teorth/erdosproblems)

## 结果分级

- **已给出推导或可重算证书的本轮原创候选**：适用于任意阶的秩不等式，独立数 33 和 35 的推论，以及 1,366 和 1,390 顶点见证。
- **已有结果复现**：两张完整块连接基准图的系数失效位置，基本块的独立多项式，以及匹配刻画。
- **只用来选参数的启发式**：以正活动度评价两种构型的高度、均值和方差，再估计有希望的规模。数值评分不能证明反例或排除某个阶数。
- **仍未解决**：两种性质的精确最小反例阶数、常数 $9/8$ 的最优性，以及所给连接图案在更大构造族内的最优性。
