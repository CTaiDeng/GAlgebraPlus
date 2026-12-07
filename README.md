# GAlgebraPlus

本项目的研究主线是锚定基于 G 代数法空间富结构的 G-PDE 求解能力边界。对每个任务明确能获得哪些观测、能否从原输入取得解或指定终值、要付出多少观测与计算成本。经典 $P$ 与 $NP$ 的关系是相应全域位成本结论的推论。[能力边界的定理与证明](GAlgebraPlus/parts/solver_boundary.texinc)

## 证明世界观与分层验收

GAlgebraPlus 不是要求每项原问题在传统数学空间重复完成独立证明的专项求解器集合，而是法空间、G 代数、G-PDE、深度上的富结构多复合反身递归与广度上的纤维丛协变共同构成的统一数学凸包络。共同证明链为：固定原题与完整量词 → 沿最粗动态任务商保结构上卷 → G 母体内分型下卷求解 → 协变与反身统一闭合 → 母空间内蕴得证 → 保结构保量词回读 → 原命题证毕。该链不含强制回到原空间再次独立证明的环节。母空间负责共同规律与逻辑证明，原空间交叉验证负责检验结论在其他表示、计算实现或具体实例中的一致性；后者不是前者成立的附加前提。

验收按七个独立层级登记，不相互替代、不相互扣减、不重复累计：

| 层级 | 本仓库的登记口径 |
| --- | --- |
| 基础障碍谱 44 项 | **均已按各自登记的定理陈述得证**；结果类型包括原问已答、反例、指定域已证、双向等价已证、精确读数与不可判定性等，这些是验收类型与覆盖域，不改变各项已得证的登记状态。 |
| 唯一额外母命题 PNP | **45 项中唯一待证母命题**：$P=NP$ 原命题待证；$P\subseteq NP$、等价重述及全部 3-SAT 分型推导均按覆盖域登记在这一项名下，不增加母命题数量。 |

**统计口径：母命题严格 45 项 ＝ 44 项已得证 ＋ 1 项待证（PNP）。** 尚未解除的内部逻辑义务描述的是向更强经典原题结论扩展时的覆盖边界，不改变该基础母题已得证的统计状态。

| 登记专题 | 本仓库的登记口径 |
| --- | --- |
| 原十四项回读义务 | 按具体命题与量词独立登记，7 项双向等价、6 项充分回读、1 项精确读数；与八族母题编号的对应关系单列。 |
| G-PDE 能力边界 | 2026-12-05 收尾，按合法输入、图册、解析前提、量词与位成本逐项验收；固定观测的同纤维反例界定该表示的读出能力。 |
| 原空间交叉验证与事件回执 | 33 个母题登记 35 条事件，23 份有限模型回执覆盖 21 个母题，其余 12 条须给齐协议与逐叶凭据；该表独立登记，不扣减母空间结论。 |
| Lean 形式化范围 | 区分完整形式化定理、参数化证明骨架、代数恒等式与回读接口、正文承担的连续分析以及实际原命题的完整形式化。 |
| 工程兑现 | 求解器与算例回执按输入登记，不构成全称数学命题成立的依据。 |

45 项母命题的内蕴、回读、原命题、开放义务、已解除前提与交叉验证状态逐项见[四十五项母命题的分层证明状态](GAlgebraPlus/proof-index.md#分层证明状态)。该表由 `proof-map.json` 的 `layered_status` 字段生成，与 `proof-index.md`、`mapping.texinc` 共用同一元数据来源。[证明索引](GAlgebraPlus/proof-index.md) · [原题验收标准](GAlgebraPlus/README.md#验收标准)

GAlgebraPlus 将障碍谱的 44 个母题按研究对象归入八族，每个编号各有一份定理、证明和验收记录。正文列明所用前提、取得的见证和适用域，纯 Lean 工程核验所映射的声明。[八族总表](#八个研究族与四十四个母题) · [正式稿](GAlgebraPlus_lawspace_proofs.pdf) · [八族逐项验收](GAlgebraPlus/proof-index.md#八族逐项验收)

> **法空间内蕴回读不构成经典原题的附加条件。** 从原题的数学基础与原始假设出发，证得覆盖完整量词的母体见证，再对同一实际输入施用已证的正向回读，所得就是经典原题的证明。验收止于这一次回读。[原题验收标准](GAlgebraPlus/README.md#验收标准)

**障碍谱的 44 项均已按各自的定理陈述验收。** 项目另登记一项经典母命题 $P=NP$，原命题待证。按母命题计，现有 **45 项**。3-SAT 的二型 G-PDE 是这项 $P=NP$ 义务的证明过程，所有中间定理共用 PNP 标识。数理逻辑、可计算性与算法信息族由基础谱的 6 项及另列的 $P=NP$ 共 7 项组成。原十四项按具体命题和量词登记，结果为 7 项双向等价、6 项充分回读、1 项精确读数。基础障碍谱的 44 项中，第 8、26 项承接原义务，其余 42 项为新增母题。前三族的 26 项中，8 项对所列原问给出肯定答案，3 项给出反例，其余 15 项各有指定范围的回读与见证。[原十四项进度表](GAlgebraPlus/README.md#原十四项证明义务进度表) · [八族逐项验收](GAlgebraPlus/proof-index.md#八族逐项验收)

物理族第 6、25、31、39 项分别取得扇区定律拼接、连续谱隙、辐射信息恢复和预测同一性的双向判据。第 30 项给出测量损伤与几何指针的精确读数。五项均有可重放的 Lean 模型见证及各自的物理适用域。[物理族五项验收](GAlgebraPlus/proof-index.md#物理基础与量子理论族) · [证明正文](GAlgebraPlus/parts/research_physics.texinc)

逻辑族给出相对独立性、相容性、不可判定性与描述长度界。生命族研究最优路径与宏观转移，信息族研究接地、解码与报告的可辨识性，治理族给出有限选民下的 Arrow 不可能性与硬约束的最大可行域。八族中，33 个母题另有 35 条事件登记。Lean 从具体有限模型构造了其中 23 份完整回执，覆盖 21 个母题。其余 12 条登记在给齐协议和逐项观测凭据时可回放。第 43 项的三个事件键各有一份回执。[各族的事件与有限模型](GAlgebraPlus/proof-index.md#各族的事件与有限模型) · [第 43 项的三份回执](GAlgebraPlus/proof-index.md#event-43)

下列 DOI 对应继承的 GAlgebra v3.2 基线。

> Gao, Z. (2026). G 代数在数论与动力学/PDE 中的统一证明框架:分型求解、法空间回读与 Lean 形式化(A Unified G-Algebra Proof Framework for Number Theory and Dynamics/PDEs: Type-Specific Solution Methods, Law-Space Readback, and Lean Formalization) (Version v3.2). Zenodo. <https://doi.org/10.5281/zenodo.24626003>

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24626003.svg)](https://doi.org/10.5281/zenodo.24626003)

### 作者：GaoZheng（高政）

[作者博客](https://mymetamathematics.blogspot.com) · [![ORCID](https://orcid.org/sites/default/files/images/orcid_16x16.png) 0009-0008-3013-6626](https://orcid.org/0009-0008-3013-6626)

## G-PDE 求解能力边界收尾

本轮证明探索于 2026-12-05 收尾。每项能力按原方程、许可源、观测、噪声、目标和成本分别验收。下表列出在这些条件下已经得到的上界、达到上界的见证，以及观测或算法的限制。

| 原输入与任务 | 已得到的读数或成本界 |
| --- | --- |
| 固定带噪报告，回读标量或整个场 | 标量的最小最坏误差为同报告目标直径的一半。Hilbert 空间中整场误差为同报告目标点的最小包围球半径。显式有限输入还可求出相应球心。[同报告纤维](GAlgebraPlus/proof-index.md#proof-thm-boundary-radius) · [整场解码](GAlgebraPlus/proof-index.md#proof-thm-joint-variance) |
| 一维零边值 Poisson 方程，由梯度恢复源场 | 只约束源的二范数时，任意正噪声允许单位最坏误差。加入一阶正则界后，在总增益至多一的确定性线性仪器中，前若干余弦探针达到最优。总能量为 $1/8$ 时，一次测量的最优平方误差为 $11/32$，两次达到完整观测的 $3/10$。[仪器最优定理](GAlgebraPlus/proof-index.md#proof-thm-energy-instruments) |
| 显式有限源库，预先求全部报告的最坏误差 | 用观测和目标两张距离表识别全部上下文中的替换。固定替换链数可在多项式位时间内精确求全部台阶。完整奇异谱决定欧氏源球的误差；对离散正交源，存在完整奇异谱和逐模对角矩均相同、临界能量仍不同的仪器。[原态替换](GAlgebraPlus/proof-index.md#proof-thm-mode-exchange) · [等谱仪器](GAlgebraPlus/proof-index.md#proof-thm-mode-isospectral) |
| 图上协变方程、有限域仿射场及可数输运 | 闭路的共同不动点决定协变解。显式仿射输入的秩给出终值歧义与最少联合补测数。固定可数构形上的守恒线性输运可逐步计算，其长期读数仍可全域不可计算。[闭路回读](GAlgebraPlus/proof-index.md#proof-thm-boundary-parallel) · [补测数](GAlgebraPlus/proof-index.md#proof-thm-boundary-instruments) · [长期读数](GAlgebraPlus/proof-index.md#proof-thm-boundary-effective) |
| 由原始 3-SAT 构造同一边值律的能量阈值 | 六型先按肯定、否定、未决合并，再从剩余原式提取可验的两档。1688、1692 条子句的两份原式都曾返回未决，现分别取得原赋值和 98 步原行否定证书。同一多项式位预算覆盖全部剩余原式仍待证；成立时推出 $P=NP$。[六型写回](GAlgebraPlus/proof-index.md#proof-thm-pnp-interval-roll) · [最终两端](GAlgebraPlus/proof-index.md#proof-thm-pnp-ordered-return) |

证据由正式稿的数学证明、Lean 声明及原输入的独立回放组成。各自核验的内容列在同一证明索引中。[正式稿 PDF](GAlgebraPlus_lawspace_proofs.pdf) · [定理与核验范围](GAlgebraPlus/proof-index.md#定理构造与核验范围) · [独立构建报告](LEAN_BUILD_REPORT.md)

## 项目目的

GAlgebraPlus 在同一 G 母体上组织八族的原题、证据与回读。第 8 项的全秩矩判据已证。沿这条路线，尚未纳入本项登记陈述的是每个合法秩、每个实际自守纤维对所有实多项式的局部化矩不等式。第 25 项已在识别出的连续理论和逐测试收敛下证明谱隙判据。四维原题要证明的结论是，对每个紧单规范群 $G$，存在符合原题公理的非平凡连续 Yang–Mills 理论，且该理论有某个正谱隙 $m_G>0$。[全秩矩与零点回读](GAlgebraPlus/proof-index.md#proof-thm-grh-family-readback) · [四维理论与谱隙](GAlgebraPlus/proof-index.md#fos-25)

数论与动力学中已给出类型化表达的有限输入，可交给纯 Lean 求解器。在周期流体中，整数加法关系筛出可能交换能量的速度模态，实际速度系数给出通量的大小与方向。在有理数域上，从黎曼 $\zeta$ 函数到任意秩的标准自守 $L$ 函数，只要核验了相应的解析输入，就能用同一种算术矩判据表述各自的零点问题。[纯 Lean 求解与理论对照](GAlgebraPlus/README.md#纯-lean-求解与理论对照) · [数论与动力学的联合应用](#数论与动力学的证书化混沌控制工具箱) · [全秩谱型与经典回读](#全秩谱型与经典黎曼猜想)

## 八个研究族与四十四个母题

编号 1 至 23 对应希尔伯特问题。跨族联系沿用原编号，例如第 16 项的极限环部分也涉及动力学，第 6 项与硬球到流体的极限有联系。[分类与覆盖证明](GAlgebraPlus/parts/research_families.texinc)

<!-- research-families:begin -->

| 一级研究族 | 母题数 | 母题编号及对象 |
| --- | ---: | --- |
| 数论族（含算术几何） | 7 | [7 超越数](GAlgebraPlus/proof-index.md#fos-07)、[8 素数分布与黎曼型零点](GAlgebraPlus/proof-index.md#fos-08)、[9 一般互反律](GAlgebraPlus/proof-index.md#fos-09)、[11 数域上的二次型](GAlgebraPlus/proof-index.md#fos-11)、[12 阿贝尔扩张的显式生成](GAlgebraPlus/proof-index.md#fos-12)、[27 BSD 猜想](GAlgebraPlus/proof-index.md#fos-27)、[42 Langlands 对应](GAlgebraPlus/proof-index.md#fos-42) |
| 动力学/PDE 族（含变分与统计力学） | 8 | [19 变分解的正则性](GAlgebraPlus/proof-index.md#fos-19)、[20 边界值问题](GAlgebraPlus/proof-index.md#fos-20)、[21 指定单值群的线性微分方程](GAlgebraPlus/proof-index.md#fos-21)、[23 变分法](GAlgebraPlus/proof-index.md#fos-23)、[26 Navier–Stokes 全局正则性](GAlgebraPlus/proof-index.md#fos-26)、[35 微观可逆与宏观不可逆](GAlgebraPlus/proof-index.md#fos-35)、[36 多体动力学与微扰失效](GAlgebraPlus/proof-index.md#fos-36)、[38 各态历经破缺](GAlgebraPlus/proof-index.md#fos-38) |
| 代数、几何与函数论族 | 11 | [3 多面体等分解](GAlgebraPlus/proof-index.md#fos-03)、[4 距离几何](GAlgebraPlus/proof-index.md#fos-04)、[5 拓扑群的 Lie 结构](GAlgebraPlus/proof-index.md#fos-05)、[13 高次方程的函数表达](GAlgebraPlus/proof-index.md#fos-13)、[14 不变量有限生成](GAlgebraPlus/proof-index.md#fos-14)、[15 Schubert 枚举几何](GAlgebraPlus/proof-index.md#fos-15)、[16 代数曲线与曲面拓扑](GAlgebraPlus/proof-index.md#fos-16)、[17 有理函数平方和表示](GAlgebraPlus/proof-index.md#fos-17)、[18 空间铺砌与最优配置](GAlgebraPlus/proof-index.md#fos-18)、[22 解析关系单值化](GAlgebraPlus/proof-index.md#fos-22)、[24 Hodge 猜想](GAlgebraPlus/proof-index.md#fos-24) |
| 数理逻辑、可计算性与算法信息族 | 6 | [1 连续统假设](GAlgebraPlus/proof-index.md#fos-01)、[2 算术相容性](GAlgebraPlus/proof-index.md#fos-02)、[10 丢番图方程可判定性](GAlgebraPlus/proof-index.md#fos-10)、[28 Gödel 不完备性解耦](GAlgebraPlus/proof-index.md#fos-28)、[29 图灵停机问题](GAlgebraPlus/proof-index.md#fos-29)、[37 Kolmogorov–Chaitin 算法信息边界](GAlgebraPlus/proof-index.md#fos-37) |
| 物理基础与量子理论族 | 5 | [6 物理学公理化](GAlgebraPlus/proof-index.md#fos-06)、[25 Yang–Mills 存在性与质量缺口](GAlgebraPlus/proof-index.md#fos-25)、[30 量子引力与测量](GAlgebraPlus/proof-index.md#fos-30)、[31 黑洞信息](GAlgebraPlus/proof-index.md#fos-31)、[39 Wigner 数学有效性问题](GAlgebraPlus/proof-index.md#fos-39) |
| 生命与复杂系统族 | 2 | [33 蛋白质折叠的组合爆炸](GAlgebraPlus/proof-index.md#fos-33)、[40 复杂涌现](GAlgebraPlus/proof-index.md#fos-40) |
| 信息、语义与认知族 | 3 | [32 符号接地](GAlgebraPlus/proof-index.md#fos-32)、[34 Shannon 信息的语义盲区](GAlgebraPlus/proof-index.md#fos-34)、[44 意识硬问题](GAlgebraPlus/proof-index.md#fos-44) |
| 社会选择与约束治理族 | 2 | [41 Arrow 社会选择不可能性](GAlgebraPlus/proof-index.md#fos-41)、[43 高阶符号演化的约束相容性](GAlgebraPlus/proof-index.md#fos-43) |
| **合计** | **44** | 编号 1 至 44 各出现一次。 |

<!-- research-families:end -->

## 跨域证明的判定与求解

跨域证明须满足**陈述完整、推导合法、每步可核验**三项要求。原题给出实际输入、合法域和完整量词。G 母体用带分型标签的分离和承载各类状态，在法对象中一并登记作用、相容条件、可容许域、观察和证书。一份带证据的法对象还可作为另一法对象的证书。《跨集合论的逻辑域》用广义集合的自指与余归纳解释这种嵌套。具体定理的依据是各自的方程、估计和回读证明。[带任务的法对象](GAlgebraPlus/parts/law.texinc#L5)

1. **保结构上卷。** 投影域尚未构造出见证时，沿任务商把原题的对象、参数和初值送入 G 母体，保留原定义域、量词次序及允许的作用。
2. **核验商坐标。** 两个状态属于同一商类，当且仅当它们在全部约定的未来测试中给出相同读数。所得任务商保持观察与后继，是所有满射精确表示的最粗共同像。[共同最粗任务商](GAlgebraPlus/parts/law.texinc#L73)
3. **分型下卷求解。** 谱型求实际矩泛函的全称正性见证，加性数论按整数关系读取素数权重，流体求整周期方程的解，动理学读取边缘分布、接触通量与速度矩。解连同实际参数、所证方程或不等式及其适用域，构成该项母体命题的证书。[四类分型内核](GAlgebraPlus/parts/g_pde_chain.texinc#L4)
4. **协变运输与反身统一闭合。** 纤维丛协变沿相容的纤维运输测试和证书，多复合反身使合法末态可用于下一次作用。统一估计须覆盖整个合法复合族。例如，在 Banach 空间中，若初始项 $h$ 和有序双线性算子 $\mathcal B$ 满足共同界 $\lVert h\rVert\le s$、 $\lVert\mathcal B\rVert\le M$ 且 $4Ms<1$，则全部有序满二叉树的复合之和给出方程 $w=h+\mathcal B(w,w)$ 的解。[有序二叉复合的统一估计](GAlgebraPlus/parts/flow_periodic.texinc#L6)
5. **跨域回读。** 将见证连同分型标签和覆盖域带回共同法状态。同一商坐标与随附证据须确定同一目标读数，保证回读与合法代表的选择无关。已证正向回读把这份见证用于原题。[联合纤维上的回读](GAlgebraPlus/parts/g_pde_chain.texinc#L32) · [共同证明链](GAlgebraPlus/parts/proof_guide.texinc#L15)

### 经典母命题 P=NP 的证明义务

**原命题待证。** 对每个可由非确定性多项式时间机器接受的二进制语言，须给出在所有输入上正确的确定性多项式时间判定机。仓库将 $P=NP$ 作为一项母命题登记在数理逻辑、可计算性与算法信息族。以下 3-SAT 归约、二型 G-PDE 和剩余域求解共同服务于这一项证明。[母命题与验收](GAlgebraPlus/proof-index.md#pnp)

#### 经 3-SAT 归约的二型 G-PDE 证明过程

Walsh 消元和变量换位在全部 3-CNF 上精确判定可满足性。活动宽度或换位块数至多按输入位长的对数增长时，已取得多项式位界。新增的匹配算法直接从原子句提取容量约束，在不交正行、负边为不交完全图的整个子域内给出满足赋值或容量不足的反证，覆盖原先的三列障碍。[消元与换位](GAlgebraPlus/proof-index.md#proof-thm-sat-orbit-readback) · [容量回读](GAlgebraPlus/proof-index.md#proof-thm-sat-capacity-matching)

对每个固定预算指数，任意 3-SAT 公式都能在多项式时间内变成当前候选会超预算、且与原式等可满足的公式。因此这个候选判错的可满足公式构成 NP-完全语言。覆盖整个剩余域的统一确定性多项式判定方法仍待证，取得后即可回读 \(P=NP\)。[剩余域归约](GAlgebraPlus/proof-index.md#proof-thm-sat-residual-complete) · [纯 Lean 变换与证明](GAlgebraPlus/lean/GAlgebra/SatLift.lean)

在该剩余域上，已将母命题所需的剩余域判定双向转化为一个离散 G-PDE 在多项式时间点值算法类中的唯一解问题。无约束的唯一解已求出，其值是只改动指定坐标到最近满足赋值的汉明距离，无可行赋值时返回 \(n+1\)。最小割可在蕴含和单位子句的整个子域上精确求值。同号变量的匹配端点只有对数多个时，分支求解也有统一多项式位界。奇环族使当前实现产生指数多个分支，整个剩余域的多项式求值仍待证。[唯一解与原题等价](GAlgebraPlus/proof-index.md#proof-thm-sat-eikonal-uniform) · [求解与位成本](GAlgebraPlus/proof-index.md#proof-thm-sat-eikonal-cut)

三阶表记录至多三个位固定后是否有满足赋值，已证其精确确定所有后续可满足读数。一次单位更新的一格即可回读任意源公式的可满足位。已有四个模型合成的多项式更新子域，这些步骤均归入上述 $P=NP$ 母命题。[三阶表](GAlgebraPlus/proof-index.md#proof-thm-pnp-signature) · [单格归约](GAlgebraPlus/proof-index.md#proof-thm-pnp-one-cell) · [四面更新](GAlgebraPlus/proof-index.md#proof-thm-pnp-four-faces)

对于这个指定格，程序可从原始输入消去同一组变量上的仿射方程。消元后，前后两组子句只需在其共同线性读数上相容，就能拼出同一份见证。共同读数的独立位数至多按输入位长的对数增长时，肯否两端均可在多项式时间内求出。已构造一族输入，使任意子句次序都需指数多个显式表项。[仿射消元与拼接](GAlgebraPlus/proof-index.md#proof-thm-pnp-affine-join) · [显式表下界](GAlgebraPlus/proof-index.md#proof-prop-pnp-join-width)

上述三部子句每条恰有一个负文字。翻转变量后，用 Horn 规则即可在多项式时间内判定这一整族及其单位约束。若输入带有由至多两个变量唯一确定的新输出，程序能从关联子句恢复其函数，消去后再逐门补回满足赋值。把这一步与显式表合在一起后，任意 3-SAT 仍可归约到给定多项式预算内返回未决的输入。[函数位消去与 Horn 求解](GAlgebraPlus/proof-index.md#proof-thm-pnp-wire-repair) · [未决域的归约](GAlgebraPlus/proof-index.md#proof-thm-pnp-wire-residual)


在同一母命题下，固定一台只返回已通过原子句核验的赋值的机器。对每个可满足的 3-CNF，已证存在长度至多 $2n\log_2\rho+O(\log(N+2))$ 的成功码，其中 $n$ 是实际变量数， $N$ 是原始位长， $\rho^3=\rho+1$、 $\rho>1$。确定性搜索这一字典可判定全部输入。要从固定机器回读 $P=NP$，尚须对每个肯定输入证明存在程序 $u$ 和时钟 $t$，使 $2^{|u|}t$ 受同一个关于 $N$ 的多项式控制。[固定程序与原命题](GAlgebraPlus/proof-index.md#proof-thm-pnp-witness-clock) · [全域编码界](GAlgebraPlus/proof-index.md#proof-thm-pnp-model-code)

块覆盖的汉明球搜索已能在所有合法三文字公式上判定两端，并返回可在原式验证的模型。对每个满足赋值，还能列出多项式多个正交方向，其中有一行与它一致的位数超过一半。经变量复制，只要能从每个可满足的放大公式在统一多项式时间内选中一行、使其相对某一模型的优势超过原变量数，即可逐位恢复模型并回读 $P=NP$。已证按违反子句最少选择方向会在一族 NP-完全的肯定输入上失败。[全域时间界](GAlgebraPlus/proof-index.md#proof-thm-pnp-hamming-cover) · [方向选择的等价式](GAlgebraPlus/proof-index.md#proof-thm-pnp-direction-choice) · [原式反例](GAlgebraPlus/proof-index.md#proof-prop-pnp-direction-score)

从原子句还能精确算出某个位值的延拓数。先提取原变量满足的仿射方程，再计算仍可违反的 $s$ 条子句的相交数，所得判定位覆盖所有输入，位时间为 $2^s\cdot\mathrm{poly}(N)$。这个方法纠正了上述首位误判。已构造两份长度为 $L$ 的奇偶环公式，一份有解，另一份无解，但它们前 $L-1$ 阶的违反数矩逐阶相等。读取原式中的环边奇偶约束即可判定这一族。全输入的统一多项式时间见证仍待证。[原模型计数](GAlgebraPlus/proof-index.md#proof-thm-pnp-affine-face-count) · [同低阶矩的奇偶环](GAlgebraPlus/proof-index.md#proof-thm-pnp-cycle-moments)

从实际子句共享的变量可以识别六变量窗口。把窗口内所有赋值共有的奇偶方程加入全局系统，同一程序可读回任意简单符号图，允许变量重命名、极性翻转及子句重排。对于一般公式，设剩余子句数为 $s$，其坐标在仿射空间中只有 $r$ 个独立读数，固定窗口宽度下的精确计数时间改进为 $2^{\min(s,r)}\cdot\mathrm{poly}(N)$。已有无解输入使这一具体程序在任何固定坐标次序下实际访问指数多个节点。[窗口与符号图](GAlgebraPlus/proof-index.md#proof-thm-pnp-window-hull) · [投影计数](GAlgebraPlus/proof-index.md#proof-thm-pnp-observed-rank) · [全域下界与固定宽度归约](GAlgebraPlus/proof-index.md#proof-thm-pnp-window-obstruction)

将全部子句同时写成非零双位读数，可得到一个全局奇偶校验方程。其唯一解的终值为正，当且仅当原式有模型。对有 $k$ 条独立校验的输入，精确求值使用 $2^k\cdot\mathrm{poly}(N)$ 位时间。子空间合并可以在多项式时间内判定整族相交平面。若每条子句恰含三个不同变量，且每个变量至少出现在三条子句中，上述字符求和程序会展开 $2^{3m-n}$ 项， $m$ 为子句数， $n$ 为变量数。[方程与唯一解](GAlgebraPlus/proof-index.md#proof-thm-pnp-syndrome-spectrum) · [实际程序的求和边界](GAlgebraPlus/proof-index.md#proof-thm-pnp-syndrome-raw-domain)

判定终值是否为正也可直接使用完美匹配。互补门可以同时写回，若所得父公式要求每行恰选一条边名，且每个名字连接两个行位置，单次一般图匹配即可判定。每份原赋值还对应一个精确的自旋能量下界，最小能量超过基线的量等于违反子句数的两倍。若从原输入取得的可定向嵌入亏格为 $g$，求值的位成本为 $4^g\cdot\mathrm{poly}(N)$。全域统一多项式见证待证。[匹配回读](GAlgebraPlus/proof-index.md#proof-thm-pnp-parity-matching) · [自旋能量](GAlgebraPlus/proof-index.md#proof-thm-pnp-parity-spin) · [互补门与父公式](GAlgebraPlus/proof-index.md#proof-thm-pnp-parity-parent)

判定父公式时可以给原子句的违反事件加正权。若权重固定后存在使能量次模的坐标翻转，一次最小割即可区分可满足与不可满足。在零损失时，剩余网络还给出原变量上的全部模型。可把多个这样的子句块各自写成二文字约束，再求合取。已有到联合修复剩余域的任意源公式归约，其中每个否定像仍使当前程序试验全部 $2^n$ 个奇偶向量， $n$ 为像中的变量数。[最小割判定](GAlgebraPlus/proof-index.md#proof-thm-pnp-cut-energy) · [原模型投影](GAlgebraPlus/proof-index.md#proof-thm-pnp-cut-projection) · [实际程序的剩余域](GAlgebraPlus/proof-index.md#proof-thm-pnp-cut-residual)

<a id="两族证明义务"></a>

对数规模的私有块可用精确边界表消去。原变量图连成单个双连通块时，程序还可从原行求出指定邻域内的最大自足支集。两份各含 465 个变量、1,255 个子句的原式均在预算内判对。任意 3-SAT 仍可编码成另一类双连通原式，使任何非空自足修复都必须覆盖全部变量。[预算内的求值](GAlgebraPlus/proof-index.md#proof-thm-pnp-scoped-fixing) · [任意源公式的归约](GAlgebraPlus/proof-index.md#proof-thm-pnp-fixing-support)

另可从原子句的符号模式求出共同平移群，并从一类任意两位都可自由指定的三文字编码恢复源公式。两份各含 62,272 个子句的输入均恢复出原来的 139 个子句。新构造同时给出零平移的 NP 完全剩余域。[无标签恢复](GAlgebraPlus/proof-index.md#proof-thm-pnp-share-inverse) · [联合程序的剩余域](GAlgebraPlus/proof-index.md#proof-thm-pnp-rigid-parity)

仿射独立代表进一步消去两类环编码的全部附加析取，在 124 个稀疏名字上恢复 31 名字的正反源式。对三角仿射选择，末端布尔多项式可按系数取基并一起回代。[仿射投影与钉位](GAlgebraPlus/proof-index.md#proof-thm-pnp-affine-fibre) · [独立代表及最小核心](GAlgebraPlus/proof-index.md#proof-thm-pnp-affine-transversal) · [环编码的原式恢复](GAlgebraPlus/proof-index.md#proof-thm-pnp-affine-ring) · [三角选择的回代](GAlgebraPlus/proof-index.md#proof-thm-pnp-affine-cascade) · [多子句联合回代](GAlgebraPlus/proof-index.md#proof-thm-pnp-boolean-pullback) · [满秩核心的模型数](GAlgebraPlus/proof-index.md#proof-thm-pnp-witness-span)

六个等价分型场各有原公式的双向回读。一、二、三甲、四甲已有统一多项式求值，三乙与四乙在未决域上互补。自动找到使每条违反面的纤维余维至多一的共同方向后，可用高斯消元区分两端。[六个分型方程](GAlgebraPlus/proof-index.md#proof-thm-pnp-six-field) · [乙型与原命题](GAlgebraPlus/proof-index.md#proof-thm-pnp-six-separator) · [共同方向的自动求解](GAlgebraPlus/proof-index.md#proof-thm-pnp-six-directions) · [整族判定与维数边界](GAlgebraPlus/proof-index.md#proof-prop-pnp-six-directions-limit)

共同仿射坐标能否把每个秩至多三的局部表准确还原为二元约束，已有完整的多项式识别。对没有共同坐标基的三元不全等分量，整体二次能量可以判否，缺边检验还可以写回等式并恢复原模型。任意固定秩的逐行观测即使全部仿射张满，剩余阈值仍与判定任意原始 3-SAT 等价。即使每个分量再允许补入任意固定条数的 NAE，正定检验的未决域仍可承载任意原式。[共同坐标的完整识别](GAlgebraPlus/proof-index.md#proof-thm-pnp-median-frame) · [固定观测秩的阈值等价](GAlgebraPlus/proof-index.md#proof-thm-pnp-median-girth) · [整体能量与写回](GAlgebraPlus/proof-index.md#proof-thm-pnp-median-energy)

六行等式写回和至多两点的共享边界已判清上轮的 112、120 行原式，并覆盖规模增长的三点连通等式网。割多面体零面给出两种乙型的精确根。在九度高围长的实际未决域，严格正定的二阶矩和所有相容的三位边缘仍可与任意原问题并存。[双端边界与六行写回](GAlgebraPlus/proof-index.md#proof-thm-pnp-port-fibre) · [割多面体零面](GAlgebraPlus/proof-index.md#proof-thm-pnp-port-cutface) · [严格正定的未决域](GAlgebraPlus/proof-index.md#proof-thm-pnp-port-residual)

私有投影在同一边界上取交，可恢复单个三位观测读不到的四位奇偶约束。两个 4096 子句的环面输入均从原式回放。任意固定的高围长及九度正定矩承诺内也有可解的两种乙型。另有无解族使任意小表边界选择都留下高秩的非线性分量。[投影与最细直和](GAlgebraPlus/proof-index.md#proof-thm-pnp-affine-port-factors) · [四端奇偶与平方和](GAlgebraPlus/proof-index.md#proof-thm-pnp-affine-port-parity) · [正定矩承诺内的可解族](GAlgebraPlus/proof-index.md#proof-thm-pnp-affine-port-girth) · [任意边界的秩下界](GAlgebraPlus/proof-index.md#proof-thm-pnp-affine-port-limit)

从原子句检索四点分隔再合并边界，可在所有母名均为九度的高围长输入上恢复两种乙型。部分无解输入的普通归结反证需要指数长度，奇偶父方程仍可在多项式位时间内求解。加入该程序后的剩余域仍接受任意 3-SAT 的归约。[五块求值与原字拼接](GAlgebraPlus/proof-index.md#proof-thm-pnp-separator-evaluation) · [全九度高围长的可解族](GAlgebraPlus/proof-index.md#proof-thm-pnp-separator-regular) · [普通归结的宽度与长度下界](GAlgebraPlus/proof-index.md#proof-thm-pnp-separator-width) · [五块求值后的实际剩余域](GAlgebraPlus/proof-index.md#proof-thm-pnp-separator-limit)

对单个超限五块，固定自满足部分字后重新检索原名图，可读出第一次分袋时尚不能取得的奇偶父方程。全九度、任意固定高围长和五点连通同时成立时也有两端可解族，剩余域仍承载任意 3-SAT。[删行后重算法空间边界](GAlgebraPlus/proof-index.md#proof-thm-pnp-return-field) · [五点连通未决域的两端回读](GAlgebraPlus/proof-index.md#proof-thm-pnp-return-connected)

对同一原式按割的侧大小保留最小代价，可在低代价割数受限、或能付费化为森林的输入上求出两端。仿射三元系给出此前未决的有解与无解族。每点只有十个例外的近常权割阈值仍可承载任意 3-SAT。[基数与割代价的场根](GAlgebraPlus/proof-index.md#proof-thm-pnp-balanced-field) · [低代价割与森林的统一求值](GAlgebraPlus/proof-index.md#proof-thm-pnp-balanced-evaluate) · [仿射三元系中的两乙根](GAlgebraPlus/proof-index.md#proof-thm-pnp-balanced-steiner) · [近常权割的全域边界](GAlgebraPlus/proof-index.md#proof-thm-pnp-balanced-limit)

对同一外部字保留成对自旋的最低值，可用整数递推精确检验。即使所有两位合并都失败，一组共享符号的多数位仍可把原式回读到二十七个坐标。三组等大且每对至多出现一次时，正文给出保证多数回读的精确缺行界，以及高围长九度原式上的局部边界。[两位最优关系的整数判据](GAlgebraPlus/proof-index.md#proof-thm-pnp-fold-envelope) · [多数纤维与缺行的精确界](GAlgebraPlus/proof-index.md#proof-thm-pnp-majority-round) · [无共同截面的两乙原根](GAlgebraPlus/proof-index.md#proof-thm-pnp-majority-latin) · [九位与十位的局部边界](GAlgebraPlus/proof-index.md#proof-thm-pnp-fold-limit)

统一本地平手偏好后，可以同时删字并按原位长控制步数。向剩余名字传递的整数场可在高围长九正则条带上求出两端，在扩张图上任意次序仍会遇到指数多个场。全零是唯一一错字、其他低能字两两相对距离接近一半时，判零仍与一般 3-SAT 等价。[共同下降与联合翻转](GAlgebraPlus/proof-index.md#proof-thm-pnp-joint-settle) · [外部场的精确续接](GAlgebraPlus/proof-index.md#proof-thm-pnp-exterior-transfer) · [高围长条带的两端](GAlgebraPlus/proof-index.md#proof-thm-pnp-exterior-strip) · [任意次序的外部场下界](GAlgebraPlus/proof-index.md#proof-thm-pnp-exterior-limit) · [唯一一错原字与判定](GAlgebraPlus/proof-index.md#proof-thm-pnp-isolated-word)

任意原式的模型数可读为三次布尔相位的带符号根值。三次项支撑互不相交，二次耦合只需五点以内的路径。在连通、所有名字正反均出现的输入上，逐外部字的截面秩对每种行分解都可超多项式；已有相消与删行可在部分原式上直接取得根值。[五点路径三次相位](GAlgebraPlus/proof-index.md#proof-thm-pnp-cubic-source) · [带符号场的截面秩](GAlgebraPlus/proof-index.md#proof-thm-pnp-cubic-transfer) · [仿射降次的最小余维](GAlgebraPlus/proof-index.md#proof-thm-pnp-cubic-sections) · [连通相位的全域边界](GAlgebraPlus/proof-index.md#proof-thm-pnp-cubic-grid) · [非零场与原模型投影](GAlgebraPlus/proof-index.md#proof-thm-pnp-cubic-support) · [任一次序的非零场障碍与奇偶修复](GAlgebraPlus/proof-index.md#proof-thm-pnp-cubic-parity-grid)

每份原公式都有保计数的二次约束表示。消去公共平移后，可从交叉系数恢复有限域乘法。在固定余维的 Frobenius 二项式族上，稀疏迹判据统一读出肯否两端。若倒数项的迹可消去，在所证线性化右端上还可通过一个二次字符在任意余维精确计数。余维一时，每个非零组合的极化秩均为 $2r-2$，依然同时容许 $2^r$ 与零个原模型。[保计数的二次约束与公共平移](GAlgebraPlus/proof-index.md#proof-thm-pnp-quadratic-source) · [字符计数与秩阈值](GAlgebraPlus/proof-index.md#proof-thm-pnp-quadratic-characters) · [有限域乘法恢复](GAlgebraPlus/proof-index.md#proof-thm-pnp-quadratic-field) · [固定余维的稀疏迹判定](GAlgebraPlus/proof-index.md#proof-thm-pnp-quadratic-trace) · [不限余维的二次迹计数](GAlgebraPlus/proof-index.md#proof-thm-pnp-quadratic-parameter) · [余维一的正反端](GAlgebraPlus/proof-index.md#proof-thm-pnp-quadratic-sharp)

极化的中心代数给出域乘法与平方零分量。域乘积允许任意跨分量仿射耦合，每个目标都有奇数个约化原像。平方零分量可以同时给出肯否两端。有符号颜色至多出现两次时可用完美匹配统一判定，放宽至三次即足以表示任意原式。[极化的中心代数](GAlgebraPlus/proof-index.md#proof-thm-pnp-polar-centroid) · [域乘积的奇数原像](GAlgebraPlus/proof-index.md#proof-thm-pnp-polar-field-product) · [平方零层的联合写回](GAlgebraPlus/proof-index.md#proof-thm-pnp-polar-dual-layer) · [平方零乘法的全域归约](GAlgebraPlus/proof-index.md#proof-thm-pnp-polar-dual-universal) · [有限秩奇偶约束](GAlgebraPlus/proof-index.md#proof-thm-pnp-polar-observation-closure) · [两次观测的匹配判定](GAlgebraPlus/proof-index.md#proof-thm-pnp-polar-observation-matching) · [三次观测的全域归约](GAlgebraPlus/proof-index.md#proof-thm-pnp-polar-three-occurrences)

整数格与单位盒的交保留每个原模型。等模列基及删去固定数目坐标后等模的系统可统一判定。对一般原式，所有二坐标投影都相容，或每个原字都只差一个坐标越界，仍足以表示全部 3-SAT。[原模型与整数单位盒](GAlgebraPlus/proof-index.md#proof-thm-pnp-box-source) · [整数格的精确坐标像](GAlgebraPlus/proof-index.md#proof-thm-pnp-box-lattice) · [有理盒的多项式位判定](GAlgebraPlus/proof-index.md#proof-thm-pnp-box-rational) · [等模列基与定数删列](GAlgebraPlus/proof-index.md#proof-thm-pnp-box-equimodular) · [二坐标投影的界限](GAlgebraPlus/proof-index.md#proof-thm-pnp-box-pair-barrier) · [单个越界坐标的归约](GAlgebraPlus/proof-index.md#proof-thm-pnp-box-one-defect) · [三倍重数的原式证书](GAlgebraPlus/proof-index.md#proof-thm-pnp-box-residue)

三个私有选择可投影为外部宽三子句，首真观测经改名与取补仍可恢复原式。整格的单温度热读数以常数误差分出原模型为空或非空。目标余类稀疏时可用素数筛判清；另一族原式用 $O(d)$ 个子句比较两个 $d$ 位字，每个阶小于 $2^d$ 的有限加法群都留下虚假的肯定读数。[私有选择的宽三投影](GAlgebraPlus/proof-index.md#proof-thm-pnp-choice-blocks) · [无标记的首真观测](GAlgebraPlus/proof-index.md#proof-thm-pnp-choice-inverse) · [原行传播证书](GAlgebraPlus/proof-index.md#proof-thm-pnp-choice-replay) · [整格最低能量](GAlgebraPlus/proof-index.md#proof-thm-pnp-choice-energy) · [单温度的热转移](GAlgebraPlus/proof-index.md#proof-thm-pnp-choice-heat) · [目标余类的稀疏求解](GAlgebraPlus/proof-index.md#proof-thm-pnp-choice-quotient) · [有限群的区分界](GAlgebraPlus/proof-index.md#proof-thm-pnp-choice-collision)

互补文字的最小割给出原二次能量的下界，隐含的整张最小割面可用二文字蕴含检验。初始双倍割差为 $g$ 时，至多用 $O((d+1)2^g)$ 次割计算判定；所有输入仍可编码到割差线性的族。另从已核验的钝角超基求得整格最低点，并以九个原位证明任意正对角度量下都可能不存在这种基。[原式与整格的二次能量](GAlgebraPlus/proof-index.md#proof-thm-pnp-roof-source) · [互补割的整张最小面](GAlgebraPlus/proof-index.md#proof-thm-pnp-roof-face) · [持续钉位与割差预算](GAlgebraPlus/proof-index.md#proof-thm-pnp-roof-gap) · [长复制链的两种端点](GAlgebraPlus/proof-index.md#proof-thm-pnp-roof-wires) · [线性割差的全域归约](GAlgebraPlus/proof-index.md#proof-thm-pnp-roof-deficit) · [钝角格的最低点](GAlgebraPlus/proof-index.md#proof-thm-pnp-roof-voronoi) · [正对角度量的超基障碍](GAlgebraPlus/proof-index.md#proof-thm-pnp-roof-obstruction)

三色位点在影点覆盖下可逐连通分量化为两份二文字系统的并。检验这个并的精确二文字外包后，允许在至多两个共享坐标上回传完整端口表，按每袋的未消相位支付位成本。即使顶点两侧均为匹配，剩余情形仍可编码任意 3-SAT。[三色位点的运输与钉位](GAlgebraPlus/proof-index.md#proof-thm-pnp-palette-source) · [影点覆盖的相位下降](GAlgebraPlus/proof-index.md#proof-thm-pnp-palette-shadow) · [二文字并的精确识别](GAlgebraPlus/proof-index.md#proof-thm-pnp-palette-union) · [共享双坐标的袋求值](GAlgebraPlus/proof-index.md#proof-thm-pnp-palette-bags) · [两侧匹配的全域归约](GAlgebraPlus/proof-index.md#proof-thm-pnp-palette-matching) · [无界相位的连通原式](GAlgebraPlus/proof-index.md#proof-thm-pnp-palette-shared)

始终有解且每个二位投影都满的三位子域，单个同色边值仍能编码任意 3-SAT。单自旋消元可恢复任意宽排除行，四端奇偶门可在无界公共接口上统一写回。[三位边值的全部关系](GAlgebraPlus/proof-index.md#proof-thm-pnp-interface-three) · [任意宽不全等消元](GAlgebraPlus/proof-index.md#proof-thm-pnp-interface-elimination) · [同法向排除余类](GAlgebraPlus/proof-index.md#proof-thm-pnp-interface-cosets) · [始终可行的三位格](GAlgebraPlus/proof-index.md#proof-thm-pnp-interface-switch) · [无界奇偶接口](GAlgebraPlus/proof-index.md#proof-thm-pnp-interface-parity) · [紧行数时钟与原式回放](GAlgebraPlus/proof-index.md#proof-thm-pnp-interface-clock)

给定逐行二维场可直接回读原模型。三维六方向即能为任意原式提供精确的逐行向量场，布尔整核仍保留母命题难度。低重数平衡行与整数能隙证书给出两端的确定性求解域。[二维相反对回读](GAlgebraPlus/proof-index.md#proof-thm-pnp-gram-plane) · [六方向相等线](GAlgebraPlus/proof-index.md#proof-thm-pnp-gram-wire) · [三维整核全域等价](GAlgebraPlus/proof-index.md#proof-thm-pnp-gram-universal) · [四面识别与匹配](GAlgebraPlus/proof-index.md#proof-thm-pnp-gram-matching) · [整数最少违行](GAlgebraPlus/proof-index.md#proof-thm-pnp-gram-minimum)

四个已证型上卷为肯否入口，三乙与四乙上卷为可识别余域。区间场的最优残差具有精确离散谱。无环单规则头可用两条不交路径判清，反链合并还覆盖固定超额行数，单个多规则头在一般情形仍能编码任意原式。[六型上卷与写回](GAlgebraPlus/proof-index.md#proof-thm-pnp-interval-roll) · [区间场的精确谱](GAlgebraPlus/proof-index.md#proof-thm-pnp-interval-spectrum) · [双路径完全判据](GAlgebraPlus/proof-index.md#proof-thm-pnp-interval-paths) · [避路与最大可行集](GAlgebraPlus/proof-index.md#proof-thm-pnp-interval-avoid) · [反链合并与超额行数](GAlgebraPlus/proof-index.md#proof-thm-pnp-interval-frontier) · [两种无环全域归约](GAlgebraPlus/proof-index.md#proof-thm-pnp-interval-universal) · [共同半整数内点](GAlgebraPlus/proof-index.md#proof-thm-pnp-interval-half)

两锚的四点距离场与原区间根精确等值。近远边奇偶及两端口最短路可求含环图的精确残差。即使随附真度量具有一致正间隔、原行距离恰相加且满足全部整数权 hypermetric 不等式，统一的布尔端点求解仍与母命题等价。[四点距离场的变分等值](GAlgebraPlus/proof-index.md#proof-thm-pnp-metric-projection) · [近远边的精确半径](GAlgebraPlus/proof-index.md#proof-thm-pnp-metric-parity) · [两端口的最短路复合](GAlgebraPlus/proof-index.md#proof-thm-pnp-metric-glue) · [七状态锐间隔](GAlgebraPlus/proof-index.md#proof-thm-pnp-metric-seven) · [对径整数权不等式](GAlgebraPlus/proof-index.md#proof-thm-pnp-metric-hyper) · [真度量随附的全域归约](GAlgebraPlus/proof-index.md#proof-thm-pnp-metric-proper)

同一 Poisson 方程的噪声能量、源先验及实际探针给出了整场回读的精确界。有限库的两张距离表可识别等价的最坏误差计算；把该计算应用于冻结未决原式时，得到三乙与四乙的两个精确读数。后续验收沿用一个原输入成本命题。[精确能量曲线](GAlgebraPlus/proof-index.md#proof-thm-energy-spectrum) · [原式标定窗口](GAlgebraPlus/proof-index.md#proof-thm-pnp-energy-window) · [互补原行写回](GAlgebraPlus/proof-index.md#proof-thm-pnp-ordered-return)

## 原两族的十四项证明义务

原十四项按具体原命题及量词登记，数论和动力学各七项。与八族母题直接对应的是第 8 项和第 26 项。按唯一母题编号，前三族净增 24 个、物理族另增 5 个、逻辑等四族再增 13 个，合计 **42 个新增母题**。第 26 项的全时间残差判据归入同一编号。[原十四项进度表](GAlgebraPlus/README.md#原十四项证明义务进度表) · [八族逐项验收](GAlgebraPlus/proof-index.md#八族逐项验收)

### 数论族

- **经典黎曼猜想（最初义务）**。这是有理数域上全秩大黎曼猜想的秩一平凡特例。取导子 $1$ 的平凡特征和虚平移 $\tau=0$，即有 $L(s,\mathbf1)=\zeta(s)$。全秩结论在这一分量上断言 $\zeta$ 的每个非平凡零点 $\rho$ 均满足 $\Re\rho=1/2$。[秩一基例](GAlgebraPlus/parts/grand_riemann.texinc#L4)
- **二元哥德巴赫猜想**。证明每个偶数 $N\ge 4$ 都能写成两个素数之和。
- **孪生素数猜想**。证明对任意阈值 $X$，存在 $p>X$，使 $p$ 和 $p+2$ 均为素数。
- **Hardy–Littlewood 素数 $k$ 元组猜想**。对每个 $k\ge 1$ 和每组固定、互异、可容许且以 $0$ 为首项的整数偏移 $\mathbf h$，证明素数元组的对数加权计数满足 $R_{\mathbf h}(X)\sim\mathfrak S(\mathbf h)X$，其中 $\mathfrak S(\mathbf h)$ 为该组的奇异级数。
- **勒让德猜想**。证明对每个整数 $m\ge 1$，开区间 $(m^2,(m+1)^2)$ 内存在素数。
- **有理数域上的全秩大黎曼猜想**。对每个 $n\ge 1$ 和 $GL_n(\mathbb A_{\mathbb Q})$ 的每个单位归一化尖点自守表示 $\pi$，证明标准 $L(s,\pi)$ 的全部非平凡零点均位于临界线。秩一涵盖经典黎曼猜想及原始 Dirichlet 特征的广义黎曼猜想。[谱目标与全秩量词](GAlgebraPlus/parts/targets.texinc#L182)

### 动力学/PDE 族

- **带光滑紧支外力的 Navier–Stokes 有限时间爆破（最初义务）**。对每个黏性系数 $\nu>0$，证明在 $\mathbb R^3$ 上存在从零初值出发、在 $0\le t<1$ 光滑且动能一致有界的不可压缩解。外力在 $\mathbb R^3\times(0,\infty)$ 上光滑紧支，且速度满足 $\limsup_{t\uparrow 1}\lVert u(t)\rVert_\infty=\infty$。[爆破目标与回读前提](GAlgebraPlus/parts/targets.texinc#L157)
- **硬球到不可压缩 Navier–Stokes–Fourier 的幂律联合极限**。在三维环面上固定相容的近 Maxwell 制备和共同光滑时间窗 $[0,T]$，证明存在独立于硬球直径 $a$ 的 $0<\beta<1$ 和 $\kappa>0$，使 $\delta=a^\beta$、 $R_a=a^{-\kappa}$ 时， $\mathbb E[N]a^2\sim\delta^{-1}$，归一化密度与速度矩在 $L^\infty([0,T];L_x^1)$ 中收敛到给定宏观解的密度与速度。联合极限包含三个子义务。[联合极限定义](GAlgebraPlus/parts/targets.texinc#L228)

  - 硬球多体相流到 BBGKY 层级，在给定合法粒子参数与可积入射接触迹时精确读取接触通量。
  - BBGKY 层级到硬球玻尔兹曼方程，在同一制备和粒子时间窗上建立碰撞项与速度矩的极限。
  - 硬球玻尔兹曼方程到不可压缩 Navier–Stokes–Fourier 方程，在共同光滑时间窗上回读应力、热通量和运输系数。

- **三维环面硬球玻尔兹曼大数据经典适定性**。对任意幅度的光滑、非负、在速度方向快速衰减且质量与能量有限的初值，证明空间非齐次硬球玻尔兹曼方程有唯一的全局非负经典解。
- **三维周期无外力 Navier–Stokes 全局光滑性**。对每个 $\nu>0$ 和每个光滑周期无散度初速度，证明无外力不可压缩 Navier–Stokes 方程有全局光滑周期速度与配套压力。[两项全局义务的原量词](GAlgebraPlus/parts/targets.texinc#L246)

### 已证法空间结果与原命题验收

**原十四项义务对应的法空间结果均已按各自的定理陈述证毕**，包括 **7 项双向等价、6 项充分回读和 1 项精确读数**。进度表按“已证结果类型”结项。双向等价须证成两个方向，充分回读须从所列母体前提推出原结论，精确读数须在指定域内证明相应等式。每一项均可查到原量词、实际取得的证据及其覆盖域。[原十四项逐项进度表](GAlgebraPlus/README.md#原十四项证明义务进度表)

记 $\Gamma_0$ 为经典原命题 $P_\sigma$ 认可的数学基础与原始假设。在 $\Gamma_0$ 内取得覆盖原量词的母体见证 $\pi_\sigma:M_\sigma$，并证得保留同一实际输入、定义域和完整量词的正向回读 $D_\sigma$ 时，蕴含消去给出

$$
\frac{\Gamma_0\vdash\pi_\sigma:M_\sigma
      \qquad \Gamma_0\vdash D_\sigma:(M_\sigma\Rightarrow P_\sigma)}
     {\Gamma_0\vdash D_\sigma(\pi_\sigma):P_\sigma}.
$$

这里 $M_\sigma$ 是经典证明中的已证引理。把 $\pi_\sigma$ 代入回读的前件，整份推导就只依赖 $\Gamma_0$。原命题在 $D_\sigma(\pi_\sigma)$ 处证毕，验收止于同一次回读。原题要求存在性时，即按所得存在性结论验收。原题明确要求显式构造时，构造随同一回读交付。Lean 定理 `GAlgebra.discharge_open_hypotheses` 形式化了用同一底理论中的证明替换开放前提的规则。[验收标准](GAlgebraPlus/README.md#验收标准) · [前提替换的 Lean 声明](GAlgebraPlus/lean/GAlgebra/Proof.lean#L40)

### 分型见证及其覆盖域

| 原命题或子义务（节选） | 母体前提或读数条件 | 已证回读与实际范围 |
| --- | --- | --- |
| 二元哥德巴赫猜想 | 对每个偶数 $N\ge4$，取和为 $N$ 的素数对的非负加权和 $G_2(N)$。 | $G_2(N)>0$ 与该 $N$ 有素数分拆等价。例如 $G_2(4)=(\log 2)^2>0$ 读出 $4=2+2$。全体偶数对应的母体命题要求上述正性对每个偶数 $N\ge4$ 成立。[和频正性与计数回读](GAlgebraPlus/parts/prime_poisson.texinc#L55) |
| 带光滑紧支外力的 Navier–Stokes 爆破 | 单位黏性下的完整周期方程存在合法非零解。 | 由同一周期解及黏性伸缩，对每个 $\nu>0$ 回读零初值、有界动能和光滑紧支外力下的有限时间爆破存在性。这条蕴含按充分回读结项。[周期回读定理](GAlgebraPlus/parts/flow_periodic.texinc#L4950) |
| 硬球多体相流到 BBGKY | 固定合法粒子参数，采用同一对称制备，入射接触迹可积。 | 固定粒子数 $N$ 时，第 $k$ 阶接触通量的系数为 $(N-k)a^2$。采用巨正则活动度归一化时，对应系数为 $\lambda a^2=\delta^{-1}$。两式均为适用域内的精确读数。[固定参数的接触通量](GAlgebraPlus/parts/kinetic_limit.texinc#L213) |
| 硬球到不可压缩 Navier–Stokes–Fourier 的幂律联合极限 | 同一制备满足中心化尾界。在粒子窗 $0\le s\le T/\delta$ 上，从一粒子边缘到玻尔兹曼解、再到宏观提升的两层未加权 $L^\infty_s L^1_{x,v}$ 误差之和为 $o(\delta)$。 | 该误差条件足以回读归一化密度与速度矩的收敛。在全局 Maxwell 平衡制备上，沿用题设的活动度归一，对任意固定 $T,\kappa>0$，原联合极限恰在 $0<\beta<1/2$ 成立。在合法的零宏观场制备 $f^\delta_{\rm in}=M(1+h_\delta)$ 上，若 $\lVert h_\delta\rVert_\infty=o(\delta)$，同一指数范围也覆盖空间非均匀的情形。[零场扰动子域](GAlgebraPlus/proof-index.md#proof-thm-research-kinetic-entropy) · [联合误差估计](GAlgebraPlus/parts/kinetic_limit.texinc#L366) · [平衡子域的证明](GAlgebraPlus/parts/kinetic_limit.texinc#L438) |

## 数论与动力学的证书化混沌控制工具箱

数论族给出整数频率关系、谱矩和离散方向分布，动力学族给出速度、碰撞和合法控制场。按应用文章的分法，一阶控制针对状态和轨迹，二阶控制选择算子和参数，三阶控制考察现有控制能力的障碍与合法扩张。每份证书都须指明所控制的量和覆盖域。

- **频带能量。** 对三维环面上的光滑无力不可压缩流，命题 10.10 用满足 $p+q=k$ 的输入对的数量、横向投影和速度模态给出跨带通量的分块上界。应用文章据此推出带外力时的衰减条件。记 $E_A$ 为有限对称频带 $A$ 的能量， $\mathcal D_A$ 为黏性耗散， $C_A(u)$ 为完整跨带通量绝对值的上界。若合法外力的带符号功率在光滑时间窗内满足 $\mathcal P_A\le\mathcal D_A-C_A(u)-\lambda E_A$，其中 $\lambda>0$，则 $E_A(t)\le E_A(0)e^{-\lambda t}$。[跨带通量估计](GAlgebraPlus/parts/kinetic_limit.texinc#L467) · [频带衰减推论](src/markdown/1795796342743_数论与动力学的联合应用价值：GAlgebra%20的证书化混沌控制工具箱.md#22-指定频带能量衰减的充分条件)
- **最少控制方向。** 对给定的全空间精确缩放旋转周期，引理 9.63 选出权重 $\beta\in(0,1/2)$。用光滑紧支无散度控制场扩张周期线性化算子，使其在相应的加权空间内具有有界线性右逆。所需的最少控制方向数恰为该周期加权返回算子的增长空间维数，即 $m_{\min}=\dim E_+$。[有限控制与最小性](GAlgebraPlus/parts/flow_periodic.texinc#L4815)
- **碰撞误差。** 在硬球速度网格上，整数球壳与模二同余确定保持动量和能量的出射对。球壳与均匀球面的角分布差异给出 Lipschitz 速度测试的单对角积分误差上界。在高斯速度权上界下，高度可除类有单独的加权预算，即只计入满足 $4^j\mid\lvert p-q\rvert^2$ 的网格指标对 $p,q$，其中 $j\ge1$。若该预算在指定时空残差范数中成立，且残差到未放大终端矩的稳定界为 $C_\delta$，则该类对宏观涨落的误差贡献由该预算乘以 $C_\delta\delta^{-3}$ 控制。[球壳角分布](GAlgebraPlus/parts/kinetic_limit.texinc#L518) · [高度可除类的误差预算](GAlgebraPlus/parts/kinetic_limit.texinc#L555)
- **可达性障碍。** 在有限维线性复形中，设已有控制的像为 $S=\mathrm{im}\thinspace B$，相容性检验 $D$ 满足 $DB=0$。同调商 $\ker D/S$ 记录相容目标的障碍类。增加满足 $DR=0$ 的控制 $R$ 后，消除的独立障碍数等于 $\dim((S+\mathrm{im}\thinspace R)/S)$。若两组输入分别限于合法集合 $K,L$，实际可达集为 $B(K)+R(L)$。[兼容扩张的有效方向数](GAlgebraPlus/parts/coverage.texinc#L79) · [受约束的可达集](GAlgebraPlus/parts/repair.texinc#L10)

这些读数各有检验对象。频带通量度量跨尺度能量传递，动力学混沌考察轨迹敏感性等性质，动理学的传播混沌则考察多粒子极限中固定阶边缘分布能否趋于乘积分布。将算术谱证书用于另一动力系统时，还须验证运输在共同定义域上保持目标测试，并计入复合产生的误差。[纤维算子的协变与组合缺陷](GAlgebraPlus/parts/g_pde_chain.texinc#L68)

## 全秩谱型与经典黎曼猜想

全秩路线先将经典 $\zeta$ 与原始 Dirichlet 纤维纳入所有 $n\ge1$ 的标准自守 $L$ 函数族，再把逐纤维的零点问题化为共同的矩测试。对已核验解析输入的每个表示 $\pi$，定理 7.38 由 $\pi$ 与对偶表示的完备函数构造平方谱 $\mu=9/4-(\rho-1/2)^2$，临界线对应实半轴 $[9/4,\infty)$。以实际算术预解式 $R_\pi$ 在原点的 Taylor 系数定义矩泛函 $\mathcal L_\pi$，定理 7.39 给出下列等价式，其中 $Z_*(\pi)$ 是去极点后完备函数的零点集。[对偶平方谱与预解式](GAlgebraPlus/parts/grand_riemann.texinc#L145) · [局部化矩正性判据](GAlgebraPlus/parts/grand_riemann.texinc#L194)

$$
\bigl[\forall\rho\in Z_*(\pi),\ \Re\rho=\tfrac12\bigr]
\quad\Longleftrightarrow\quad
\bigl[\forall p\in\mathbb R[t],\ 0\le\mathcal L_\pi(tp^2)
  \le\tfrac49\thinspace\mathcal L_\pi(p^2)\bigr].
$$

矩正性成立时，同一矩泛函给出满足 $0\le T_\pi\le(4/9)I$ 的有界自伴算子。交换 $\pi$ 与其对偶保持同一组矩读数。定理 7.40 对整个秩域取全称，证明全族矩判据与全秩零点命题双向等价。覆盖全部秩、表示和实多项式的矩见证可以按指标限制到任一子族。若从 $n\ge2$ 的高秩结果出发，拼成全秩结论还须提供秩一基例。[正算子闭合](GAlgebraPlus/parts/spectral_moments.texinc#L76) · [全秩矩判据](GAlgebraPlus/parts/grand_riemann.texinc#L231) · [秩一与高秩的拼接](GAlgebraPlus/parts/grand_riemann.texinc#L4)

给定全秩矩见证 $\Pi$，取导子为 $1$ 的平凡特征与零虚平移对应的秩一分量 $\Pi(1,\mathbf1)$。记经典 $\zeta$ 的预解式和矩泛函为 $R,\mathcal L$。该分量自对偶，完备函数的对偶乘积为 $\xi^2$，故 $R_{\mathbf1}=2R$、 $\mathcal L_{\mathbf1}=2\mathcal L$。将两条矩不等式同除以 $2$，即得覆盖全部实多项式的 $\pi_\zeta$。若 $\Pi$ 及所用解析输入均从原始数学基础 $\Gamma_0$ 内蕴证得， $D_\zeta(\pi_\zeta)$ 就在同一次回读中给出经典黎曼猜想的无条件证明。[全秩见证的秩一限制](GAlgebraPlus/parts/grand_riemann.texinc#L231) · [经典矩判据的正向回读](GAlgebraPlus/parts/spectral_moments.texinc#L155)

导子 $1$ 的主特征与其对偶在每个正整数上都取值 $1$，故 $L(s,\mathbf1)=\zeta(s)$。Lean 证明，对每个算术截断和每个测试多项式，平凡纤维的矩都等于经典矩的两倍。经典矩序列趋于 $x$ 当且仅当平凡纤维的矩序列趋于 $2x$。正文由局部一致收敛给出实际 $\xi$ 的 Taylor 系数。Lean 据此识别自对偶平方，对负对数导数取系数，再在 $tp^2$、 $p^2$ 上特化同一个矩等式。[算术极限的等价](GAlgebraPlus/lean/GAlgebra/TrivialFiber.lean#L341) · [矩恒等式](GAlgebraPlus/lean/GAlgebra/TrivialFiber.lean#L418) · [秩一回读](GAlgebraPlus/lean/GAlgebra/TrivialFiber.lean#L429)

证明的复用价值也可以按任务核算。按专题文章的成本模型，若共同母体的一次构造与求解耗费 $C$，每项任务相对独立证明在扣除上卷、回读费用后平均节省 $b>0$，则 $N$ 项任务在 $Nb>C$ 时产生净节省。[证明复用的成本模型](src/markdown/1795796903721_从广义黎曼猜想到经典黎曼猜想：GAlgebra%20的高阶统一价值.md#42-两种证明组织方式的成本)

## 阅读入口

- [本次收尾的适用范围与证据](#g-pde-求解能力边界收尾) · [程序输入与原始回放](GAlgebraPlus/README.md#求解能力边界的收尾记录)
- [正式稿 PDF](GAlgebraPlus_lawspace_proofs.pdf) · [TeX 主文件](GAlgebraPlus_lawspace_proofs.tex)
- [经典母命题 P=NP 的证明义务](GAlgebraPlus/proof-index.md#pnp)
- [八族的 44 个母题及其主归属](GAlgebraPlus/proof-index.md#八个研究族与四十四个母题) · [八族逐项验收](GAlgebraPlus/proof-index.md#八族逐项验收)
- [跨域证明的完备性判定：求解在G母体与回读处的证毕](src/markdown/1795691852770_跨域证明的完备性判定：求解在G母体与回读处的证毕.md)
- [跨集合论的逻辑域：GAlgebra的证明世界观与方法论](src/markdown/1795693012000_跨集合论的逻辑域：GAlgebra的证明世界观与方法论.md)
- [GAlgebraPlus 所有证明义务的证据链审计](src/markdown/1795704572379_GAlgebraPlus%20所有证明义务的证据链审计.md)
- [法空间内蕴证明与经典原命题的无条件证明](src/markdown/1795785591720_法空间内蕴证明与经典原命题的无条件证明.md)
- [数论与动力学的联合应用价值：GAlgebra 的证书化混沌控制工具箱](src/markdown/1795796342743_数论与动力学的联合应用价值：GAlgebra%20的证书化混沌控制工具箱.md)
- [从广义黎曼猜想到经典黎曼猜想：GAlgebra 的高阶统一价值](src/markdown/1795796903721_从广义黎曼猜想到经典黎曼猜想：GAlgebra%20的高阶统一价值.md)
- [证明链、义务与进度](GAlgebraPlus/README.md)
- [TeX 与 Lean 声明索引](GAlgebraPlus/proof-index.md) · [公开文献登记](GAlgebraPlus/sources.json)
- [Lean 编译与核验报告](LEAN_BUILD_REPORT.md)

## 复核

在仓库根目录使用 Python 3.11 或更高版本复核。第一条命令对照 TeX、Lean 与索引，有三份汇编时可加 `--source-dir .\res` 核验原文摘要和行段。第二条核对原十四项、基础谱 44 项、另列的 $P=NP$ 母命题及其证明步骤，并核对事件回执和构建指纹。第三条检查现行 Markdown 的本地链接、标题锚点、行号和研究文章格式。修订分类后用 `check_mapping.py --write` 同步生成首页分类表和索引。[义务验收脚本](audit/check_obligations.py) · [文档核对脚本](audit/check_documentation.py)

```powershell
python -B .\audit\check_mapping.py
python -B .\audit\check_obligations.py
python -B .\audit\check_documentation.py --check-archive
```

数学库和求解程序均使用 Lean 4.36.0。运行 `Set-Location GAlgebraPlus` 后执行 `lake build`，再用 `lake exe gplus solve examples/curl.json` 求解。理论层复用原有声明和官方 `Init`，命令行以工具链随附的 JSON 库读写证书，Lake 外部包数为零。物理五项及逻辑等四族的正负对照可在构建后独立重放。[构建与公理审计](LEAN_BUILD_REPORT.md#证明覆盖范围) · [复核步骤与事件重放命令](GAlgebraPlus/README.md#复核)

使用带 CJK 宏包的 pdfLaTeX 编译正式稿，输出到 `out/tex/`。

```powershell
.\compile_notebook_tex.ps1 -TexTargets 'GAlgebraPlus_lawspace_proofs.tex' -OutputDir 'out/tex'
```

## 许可

版权所有 © 2026 GaoZheng（高政）。

| 材料 | 许可 |
| --- | --- |
| 原创代码（包括 Lean 形式化代码和仓库脚本）、构建和维护配置、仓库级维护文档 | [Apache License 2.0](LICENSE) |
| 正式稿的 TeX 与 PDF、TeX 分节及声明所列配套研究材料中的原创内容 | [CC BY-NC-ND 4.0 文稿许可](LICENSE-IP) |

引用内容、第三方材料及已有独立许可声明的材料遵循各自的权利和许可声明。
