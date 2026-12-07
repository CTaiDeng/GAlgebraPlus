# GAlgebraPlus

本项目的研究主线是锚定基于 G 代数法空间富结构的 G-PDE 求解能力边界。对每个任务明确能获得哪些观测、能否从原输入取得解或指定终值、要付出多少观测与计算成本。经典 $P$ 与 $NP$ 的关系是相应全域位成本结论的推论。[观测误差、闭路输运与许可仪器](parts/solver_boundary.texinc)

## 证明世界观、内蕴得证与分层验收

GAlgebraPlus 的统一数学凸包络由法空间、G 代数、G-PDE、深度上的富结构多复合反身递归与广度上的纤维丛协变组成。共同链为：固定原题与完整量词 → 沿最粗动态任务商保结构上卷 → G 母体内分型下卷求解 → 协变与反身统一闭合 → 母空间内蕴得证 → 保结构保量词回读 → 原命题证毕。母空间承担共同规律与目标命题的逻辑证明；原空间交叉验证承担检验已建立结论在其他表示、计算实现或具体实例中的一致性，不是母空间证明成立的附加前提。理论物理与实验物理的职责划分可作类比，且仅作类比：物理模型的经验真实性仍须接受经验检验。

| 登记层级 | 本包的口径 |
| --- | --- |
| 44 项基础障碍谱 | **均已按各自登记的定理陈述得证**。结果类型含原问已答、反例、指定域已证、双向等价已证、精确读数与不可判定性等，这些是验收类型与覆盖域，不改变各项已得证的登记状态。 |
| 唯一额外母命题 PNP | **45 项中唯一待证母命题**：$P=NP$ 原命题待证。全部 3-SAT 分型、二型 G-PDE、三阶表与单格求值均归属这一项，不重复计数。 |

**统计口径：母命题严格 45 项 ＝ 44 项已得证 ＋ 1 项待证（PNP）。** 分层表中的开放义务是向更强经典结论扩展的覆盖边界，不改变该基础母题已得证的统计状态。
| 原十四项回读义务 | 按具体命题与量词独立登记，7 项双向等价、6 项充分回读、1 项精确读数。 |
| G-PDE 能力边界 | 按合法输入、图册、解析前提、量词与位成本逐项验收，固定观测的同纤维反例单列。 |
| 原空间交叉验证 | 33 个母题登记 35 条事件，23 份有限模型回执覆盖 21 个母题；其余 12 条须给齐协议与逐叶凭据。未完成交叉验证不否定已闭合的母空间证明。 |
| Lean 与正文范围 | 分别登记内核核验、参数化骨架、代数恒等式、正文连续分析证明与完整形式化原命题。 |

**术语按数学类型使用。** $\pi:M$ 为母空间内蕴证明项；存在性证明证书、构造性证书、内部逻辑未闭合义务、已证引理、原空间交叉验证、实例回执、工程兑现待完成与形式化覆盖待扩张分别登记。尚未证明的全称前提不得仅改名转移为交叉验证义务；已经内蕴证成的命题不得因缺少额外实例回执而改记为未闭合义务。详见[四十五项母命题的分层证明状态](proof-index.md#分层证明状态)与[验收标准](#验收标准)。

《GAlgebraPlus 研究族的法空间证明与回读》将基础障碍谱的 44 个母题按研究对象归入八族。项目另登记一项经典母命题 $P=NP$，归入数理逻辑、可计算性与算法信息族。每个障碍谱编号有一个主归属，交叉引用和同一母题的新判据均沿用该编号。[母命题 P=NP](proof-index.md#pnp) · [八族母题总表](proof-index.md#八个研究族与四十四个母题) · [正式稿](../GAlgebraPlus_lawspace_proofs.pdf)
[证明指引](parts/proof_guide.texinc) 给出各内核的原量词、母体前提与回读。
[证明索引](proof-index.md) 对照正文使用处、对应公开文献或附录位置，以及 Lean 声明与实际核验范围。
[六项公开文献](sources.json) 按指定版本登记作者、年份、题名和 DOI。[附录基础](parts/internal_basis.texinc) 给出有限路径、支持因子化和各题的解析输入。

## G-PDE 求解的能力边界

含噪实标量终值的最小最坏误差等于同报告纤维目标直径上确界的一半。固定可数构形输运的长期读数可以是 1-Lipschitz 而全域不可计算。一维 Dirichlet–Poisson 方程从梯度测量回读源项范数时，单位源项球与有一阶正则界的源项球具有不同的最坏误差。有限图的双射输运由树外闭路的共同不动点判清，显式素域仿射关系的解、唯一终值或异值同观测的两份原场均可通过消元取得。[能力边界定理](parts/solver_boundary.texinc)

二元仿射场的可执行入口为 `python scripts/gpde_transport.py field.json`，从仓库根目录运行。例如，两个独立状态位共用一个总奇偶目标，允许测量它们各自的值：

```json
{"names":["x","y"],"target":[["x","y"]],"probes":[["x"],["y"]],"selected":[0]}
```

输出中的 `ambiguity` 是可能终值数的二进制对数。此例为 1，读满两台原始仪器后为 0，仅读指定的第 0 台后仍为 1。若硬件允许测量其线性组合，一次读取两行之和即可。数组索引从零开始。每条 `equations` 或 `observations` 记录写为 `{"terms":["x"],"value":1}`。每条 `transports` 记录用 `source`、`target` 名字列表、二元系数矩阵 `linear` 及向量 `offset` 表达目标等于矩阵乘源加偏移。解、矛盾证书与不可分的两份原场使用这些输入的物理名字或行号。[求解与原行回放](../scripts/gpde_transport.py)

有限有理观测表可从仓库根目录运行 `python scripts/gpde_observation_radius.py field.json`。例如下表中两态相距 1，误差半径 1/2 时可收到同一份报告。输出给出使两态均可能的报告、原态名字和最优误差 1/2。可选的 `allowed_reports` 限定许可报告，`received` 用于查询实际报告的最优中点估计。[观测误差求值](../scripts/gpde_observation_radius.py)

```json
{"states":[{"id":"a","q":[0],"value":0},{"id":"b","q":[1],"value":1}],"epsilon":"1/2","received":["1/2"]}
```

整场目标可用同一报告上的向量样本回读。运行 `python scripts/gpde_joint_radius.py field.json --order 2`，输入与标量表同形，把每个 `value` 改为有理坐标数组。输出 `lower_squared` 与 `upper_squared` 是联合最坏平方误差的经证明界，附共同报告、支撑原态及其权重。省略 `--order` 时按实际目标仿射维数求精确值。给定单份报告可将其作为唯一许可报告。显式有限报告表与固定观测维数的多项式精确算法由正文的凸规划定理给出。[联合误差和精度界](parts/joint_readback.texinc) · [求值程序](../scripts/gpde_joint_radius.py)

从原始 DIMACS 文件运行 `python scripts/pnp_joint_poisson.py source.cnf`，可得同一 Dirichlet–Poisson 方程的两档整场平方误差。入口按原表计算费用，预算足够时交回最优原字与团。冻结未决的 320、324 行原式在相同的 2047 个物理模态上得到 511/512、510/511。[两端的等价命题及预算](parts/sat_joint_poisson.texinc) · [原公式入口](../scripts/pnp_joint_poisson.py)

若要直接恢复收到报告时的整份场，在同一输入增加 `received`，运行 `python scripts/gpde_joint_radius.py field.json --local-relative 1/8`。输出 `estimate` 是可以使用的场估计，上界逐一覆盖此报告的所有相容原态，下界可由所附权重独立验算。达到给定相对误差的位成本对精度倒数和输入位长均为多项式。[估计与双侧证书](parts/joint_readback.texinc)

总能量噪声以全部测量误差的平方和计费。脚本 `python scripts/gpde_energy_radius.py field.json` 接收有理观测库，`noise_squared` 求最坏平方误差，`received` 求同时适用于所有噪声尺度的估计。选择同一脚本的 `dirichlet` 问题，输入 `{"problem":"dirichlet","regularity":1,"noise_squared":"1/8"}` 时最优平方误差为 3/10，原场见证在第一、第二模分别花去 1/15、14/15 的先验能量。有限仪器数用 `modes` 指定，`target_squared` 另求达到指定误差的最少仪器数。仪器的联合增益须至多一，允许依先前读数选测。[精确能量、最优仪器与原场回读](parts/energy_readback.texinc) · [可执行求值](../scripts/gpde_energy_radius.py)

等能量探针的图文件给出零起始模态编号和无向边。命令 `python scripts/gpde_energy_graph.py graph.json` 输出从一个模态到全库的最低共同报告能量。使用 `--dimacs source.cnf` 可从原始子句取得单位噪声半径的标定区间、容许扰动与两端回执。700、704 行的两份冻结未决原式在原始整表预算超限时，分别由原分量得到肯定与否定端。[标定窗口及原公式](parts/sat_energy_poisson.texinc) · [图与原式入口](../scripts/gpde_energy_graph.py)

### 求解能力边界的收尾记录

原始观测和目标的两张平方距离表能判定一个原态能否在所有上下文中替换另一个。替换链数固定时，全部噪声能量对应的最优误差台阶均可从原表精确求出。若给出的链只近似成立，程序交回观测能量和目标损失两个方向上的误差界。同一 Poisson 仪器的完整奇异谱可以决定欧氏源球的恢复误差；两张逐模对角矩也相同的仪器在离散正交源库上仍能有不同的临界能量。[原态替换与谱数据的适用范围](parts/mode_order.texinc)

命令 `python scripts/gpde_mode_order.py field.json` 读取含 `states` 的原态表，`noise_squared` 取给定预算下的误差和原模态，`selection_budget` 控制所枚举的末段组合数。可选 `chains` 由原标签组成，提交建议链时程序直接测量其两种余量。命令 `python scripts/gpde_twin_probes.py graph.json` 从无向邻接原表读取相同外部行的类，选择 `critical_order` 可直接核验指定阶的低端。`python scripts/gpde_mode_order.py --dimacs source.cnf` 从原始 DIMACS 求解，并以最初公式的仪器参数回读。1688、1692 行两端各写回 435 个较短子句，并入已证域。其余原式的共同多项式位成本仍待证，经典复杂度母命题沿用同一义务。[场求值程序](../scripts/gpde_mode_order.py) · [原探针商图程序](../scripts/gpde_twin_probes.py) · [原式合并与写回](parts/sat_ordered_modes.texinc)

从仓库根目录可用本节列出的命令复核本节的原式回读。固定观察条件、最坏整场损失与实际运行成本分别登记。来源清单、本次对应的声明和文稿证明可按同一标签交叉核对。[收尾验收表](../README.md#g-pde-求解能力边界收尾) · [构建与原行证据](../LEAN_BUILD_REPORT.md)

## 研究族与验收范围

原十四项按具体命题和量词登记。八族按母题编号登记。数论 7 项、动力学/PDE 8 项、代数几何与函数论 11 项，共 26 个母题。与原十四项直接对应的是第 8、26 项。前三族按唯一编号净增 24 个母题，八族合计净增 42 个。[原十四项进度表](#原十四项证明义务进度表) · [第 8 项](proof-index.md#fos-08) · [第 26 项](proof-index.md#fos-26)

物理基础与量子理论族的 5 项已按范围验收。第 6、25、31、39 项为双向判据，第 30 项为精确读数，每项有独立的 Lean 事件回执。[物理族五项](proof-index.md#物理基础与量子理论族) · [物理专题](parts/research_physics.texinc)

逻辑 6 项给出相对独立性、相容性、不可判定性和描述长度界。生命 2 项给出路径最优性与宏观转移判据。信息 3 项刻画接地、解码和自适应报告的辨识范围。治理 2 项证明有限选民下的 Arrow 定理及硬约束的最大可行域。基础障碍谱 **44/44 个母题已按所列陈述验收**。另列的 $P=NP$ 原命题待证。例如，第 10 项由可计算归约和经典表示定理取得原题的否定答案。第 39 项对一般系统比较全部实验串，其两次采样判据另要求候选序列服从同一二阶递推。[第 10 项](proof-index.md#fos-10) · [第 39 项](proof-index.md#fos-39) · [全部验收记录](proof-index.md#八族逐项验收) · [八族逐项证据链](../src/markdown/1795704572379_GAlgebraPlus%20所有证明义务的证据链审计.md#3-八个研究族的四十四项母题)

33 个母题另有 35 条 A、B、AB、C 事件登记。三个漂移模型、五个物理模型以及逻辑等四族的十五个模型，共从原始有限输入构造 23 份完整回执，覆盖 21 个母题。其余 12 条使用通用事件定理，实际回放的输入包括协议、原子断言和来源。每一行都能分别定位事件回执与原对象的数学回读。[分族统计](proof-index.md#各族的事件与有限模型) · [事件、母体前提与原对象结论](proof-index.md#三十三项内蕴回读验收)

## 证明链

**固定原命题、实际输入和完整量词 → 沿任务商保结构上卷到 G 母体 → 分型下卷求取母体见证 → 纤维丛协变与多复合反身统一闭合 → 将见证回读到投影域。**

在投影域尚未构造出见证时，任务商保留合法运算和终端读数，证据与商坐标一并携带。同一商坐标和证据下的目标读数一致时，回读在合法代表上良定义。[法空间证明链](parts/proof_guide.texinc) · [任务商与回读良定义](parts/g_pde_chain.texinc#L32)

## 验收标准

> **法空间内蕴回读不构成经典原题的附加条件。** 记 \(\Gamma_0\) 为原题认可的数学基础与原始假设。在 \(\Gamma_0\) 中取得覆盖原量词的见证 \(\pi_\sigma:M_\sigma\) 后，\(M_\sigma\) 就是证明中的已证引理。

正向回读 \(D_\sigma\) 保持同一实际输入、定义域和完整量词。对它应用蕴含消去规则（modus ponens），得到

$$
\boxed{\frac{\Gamma_0\vdash\pi_\sigma:M_\sigma\qquad\Gamma_0\vdash D_\sigma:(M_\sigma\Rightarrow P_\sigma)}
{\Gamma_0\vdash D_\sigma(\pi_\sigma):P_\sigma}}.
$$

**经典原命题在这一次回读处证毕。** 最终推导的开放假设全部属于 \(\Gamma_0\)。原题要求存在性时，按回读所得的存在性结论验收。原题明确要求显式构造时，构造随同一推导交付。[共同回读与证明指引](parts/proof_guide.texinc#L32) · [前提消去的 Lean 声明](lean/GAlgebra/Proof.lean#L40)

进度表以“已证结果类型”登记定理。两向均证登记为双向等价，从 \(M_\sigma\) 推出 \(P_\sigma\) 登记为充分回读，读数等式按适用域结项。全域见证尚未取得时，注明该路线尚未纳入登记的内容及已有见证的覆盖域。[原十四项进度表](#原十四项证明义务进度表) · [Lean 官方文档《命题与证明》](https://lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/)

<a id="整体证明义务完成进度表"></a>

## 原十四项证明义务进度表

核对日期 **2026-12-05**。全稿有 **469 条 TeX–Lean 映射**。按原义务登记的 **14 项法空间结果均已得证**，包括 **7 项双向等价、6 项充分回读和 1 项精确读数**，对应 2 项最初义务及 12 项追加义务或子义务。[义务定义](parts/targets.texinc#L140)

表中列明回读的母体前件、实际已证的母体内容及其覆盖域。覆盖原量词的母体证明与已证正向回读合成时，原命题在回读处证毕。固定参数的接触通量、Maxwell 平衡及所列零场扰动子域的联合极限，均按已取得见证的范围登记。

| 归属 | 原命题与量词 | 回读所用母体命题或读数条件 | 已证母体内容及覆盖域 | 已证回读或精确读数 | 已证结果类型 |
| --- | --- | --- | --- | --- | --- |
| 最初 | **经典黎曼猜想** \(\mathsf B_{\mathbf 1}\)。全秩大黎曼猜想在 \(\mathbb Q\) 上的秩一平凡特例，要求实际 \(\zeta\) 的每个非平凡零点 \(\rho\) 均满足 \(\Re\rho=\tfrac12\)。 | \(\mathsf E_\zeta\) 要求每个 \(p\in\mathbb R[t]\) 满足 \(0\le\mathcal L(tp^2)\le(4/9)\mathcal L(p^2)\)。给定全秩矩见证 \(\Pi\)，取平凡特征与零虚平移，将 \(\Pi(1,\mathbf1)\) 的两条不等式同除以 \(2\)，即得 \(\pi_\zeta:\mathsf E_\zeta\)。[母体命题](parts/targets.texinc#L146) · [全秩见证的限制](parts/grand_riemann.texinc#L231) | 在该分量，\(L(s,\mathbf1)=\zeta(s)\)，自对偶乘积为 \(\xi^2\)，故 \(\mathcal L_{\mathbf1}=2\mathcal L\)。正文给出算术系数极限的实现。Lean 在同一输入上核验全部 Taylor 系数和每个实多项式的倍数关系。[矩恒等式](lean/GAlgebra/TrivialFiber.lean#L418) · [秩一特例](parts/grand_riemann.texinc#L231) | \(\mathsf E_\zeta\Longleftrightarrow\mathsf B_{\mathbf 1}\)。正向回读 \(D_\zeta(\pi_\zeta):\mathsf B_{\mathbf 1}\) 证毕经典命题。[回读定理](parts/spectral_moments.texinc#L155) | **双向等价已证** |
| 最初 | **带光滑紧支外力的 Navier–Stokes 有限时间爆破**。每个 \(\nu>0\)，全空间上零初值、\(0\le t<1\) 光滑、动能有界且 \(\limsup_{t\uparrow1}\lVert u(t)\rVert_\infty=\infty\)，外力在 \(\mathbb R^3\times(0,\infty)\) 光滑紧支。 | \(\mathsf E_{\rm per}\)。单位黏性下存在合法的 \((a,R,v)\)，满足 \(F_{a,R}(v)=0\) 及 \(v\not\equiv0\)。[母体存在性](parts/targets.texinc#L168) | 整周期有序复合在所列条件下给出尾方程闭合，并保留接缝、远场迹及已核验的有限读数。[整周期闭合](parts/flow_periodic.texinc#L216) · [有限读数](parts/flow_periodic.texinc#L4619) | \(\mathsf E_{\rm per}\Longrightarrow\mathsf P_{\rm NS}\)。控制右逆及紧支脉冲给出回读，黏性伸缩覆盖每个 \(\nu>0\)。[周期回读](parts/flow_periodic.texinc)（`lem:flow-period-controlled-inverse`、`thm:flow-period-pulse-readback`） | **充分回读已证** |
| 追加 | **二元哥德巴赫猜想**。每个偶数 \(N\ge4\) 为两个素数之和。 | 对每个偶数 \(N\ge4\)，\(G_2(N)>0\)。[和频条件](parts/prime_poisson.texinc#L66) | 去阻尼后的和频 \(G_2(N)\) 精确读取加权素数对。[整数关系投影](parts/prime_poisson.texinc#L4) 每个充分大的二倍尺度已有正比例的偶数具有足量素数分拆。[正比例见证](parts/research_arithmetic.texinc#L25) | 各 \(N\) 的 \(G_2(N)>0\) 与该 \(N\) 有素数分拆等价。[计数回读](parts/prime_poisson.texinc)（`prop:prime-additive-readback`） | **双向等价已证** |
| 追加 | **孪生素数猜想**。对每个阈值 \(X\) 存在 \(p>X\)，且 \(p,p+2\) 均为素数。 | \(T_{(0,2)}(t)\to\infty\)（\(t\downarrow0\)）。[差频条件](parts/prime_poisson.texinc#L67) | 差频 \(2\) 的 Abel 迹给出孪生素数对的非负加权和。[差分投影](parts/prime_poisson.texinc#L55) | \(T_{(0,2)}(t)\to\infty\)（\(t\downarrow0\)）与素数对首项无界等价。[计数回读](parts/prime_poisson.texinc)（`prop:prime-additive-readback`） | **双向等价已证** |
| 追加 | **Hardy–Littlewood 素数 \(k\) 元组猜想**。每个 \(k\ge1\) 及每个固定、互异、可容许且以 \(0\) 为首项的偏移组。 | 每个可容许偏移组的加权计数 \(R_{\mathbf h}(X)\sim\mathfrak S(\mathbf h)X\)。[渐近条件](parts/prime_poisson.texinc#L73) | 关系投影精确给出 \(R_{\mathbf h}(X)\)，可容许组的奇异级数 \(\mathfrak S(\mathbf h)\) 为正。[加权计数](parts/prime_poisson.texinc#L55) | 每组的 \(R_{\mathbf h}(X)\sim\mathfrak S(\mathbf h)X\) 与普通计数 \(\pi_{\mathbf h}(X)\sim\mathfrak S(\mathbf h)X/(\log X)^k\) 等价。[加权渐近回读](parts/prime_poisson.texinc)（`prop:prime-additive-readback`） | **双向等价已证** |
| 追加 | **勒让德猜想**。每个整数 \(m\ge1\) 的 \((m^2,(m+1)^2)\) 含有素数。 | 对每个 \(m\ge1\)，\(I(m)>0\)。[区间条件](parts/prime_poisson.texinc#L80) | 同一素数场的去阻尼系数在平方区间求和，精确给出 \(I(m)\)。[区间读数](parts/prime_poisson.texinc#L55) 每个充分大的二倍尺度已有正比例的平方区间含有足量素数。[平方窗见证](parts/research_arithmetic.texinc#L25) | 各 \(I(m)>0\) 与对应开区间含有素数等价。[区间回读](parts/prime_poisson.texinc)（`prop:prime-additive-readback`） | **双向等价已证** |
| 全秩子义务 | **原始 Dirichlet 特征的广义黎曼猜想**。每个实际原始特征的全部非平凡零点。 | 每个实际原始 Dirichlet 纤维满足全称局部化矩条件 \(\mathsf E_\pi\)。[矩条件](parts/grand_riemann.texinc#L194) | Fourier–Mellin、对偶平方谱与虚平移给出秩一解析输入。[秩一输入构造](parts/grand_riemann.texinc#L45) | 逐纤维全称局部化矩正性与该特征的临界线命题等价。[自守矩回读](parts/grand_riemann.texinc)（`thm:grh-localized-moments`） | **双向等价已证** |
| 追加 | **有理数域上的全秩大黎曼猜想**。每个 \(n\ge1\) 和每个单位归一化尖点自守 \(\pi\) 的标准 \(L(s,\pi)\) 的全部非平凡零点。 | 在给定解析输入的秩域内，每个 \(\pi\) 满足全称局部化矩条件 \(\mathsf E_\pi\)。[全秩判据](parts/grand_riemann.texinc#L231) | 对偶平方谱保留原零点与中心重数。在所列解析输入及矩条件下给出算子完成。秩一平凡纤维的对偶乘积为 \(\xi^2\)，故 \(R_{\mathbf1}=2R\)、\(\mathcal L_{\mathbf1}=2\mathcal L\)。[平凡分量回读](lean/GAlgebra/TrivialFiber.lean#L429) · [平方谱](parts/grand_riemann.texinc#L145) · [算子完成](parts/grand_riemann.texinc#L194) | 全族矩条件与全秩零点命题等价。全秩结论限制到平凡特征和零虚平移，即得经典黎曼猜想。[矩回读与经典特例](parts/grand_riemann.texinc#L231) | **双向等价已证** |
| 联合极限子义务 | **硬球多体相流 → BBGKY**。固定合法粒子参数和可积入射接触迹，取 \(j\le k\le N\)。 | 同一对称制备下合法多体密度的边缘信息及可积入射接触迹。 | 已证边缘化的积分复合、接触面通量及弹性碰撞不变量，覆盖所列固定参数和接触迹条件。 | 保留所列接触迹条件，固定 \(N\) 与活动度归一分别读取系数 \((N-k)a^2\) 与 \(\lambda a^2\)。[通量回读](parts/kinetic_limit.texinc#L213) | **原域内精确读数已证** |
| 联合极限子义务 | **BBGKY → 硬球玻尔兹曼**。同一制备和粒子时间窗 \(s\le T/\delta\) 上的碰撞与速度矩。 | 固定 \(\delta\) 时，初值、输运测试及入射接触配对按所列弱式收敛。配对极限为同地乘积。[弱式条件](parts/kinetic_limit.texinc#L251) | 对给定可积入射接触迹已证固定参数的时间弱式及碰撞不变量。[接触通量](parts/kinetic_limit.texinc#L213) | 给定收敛读取 \(Q(f,f)\) 的弱式。中心化尾界下，给定共同窗的 \(D_{\rm BG}=o(\delta)\) 可参与归一化矩的联合读回。[误差合成](parts/kinetic_limit.texinc#L366)（`thm:kinetic-joint-budget`） | **充分回读已证** |
| 联合极限子义务 | **玻尔兹曼 → 不可压缩 Navier–Stokes–Fourier**。近 Maxwell 制备的共同光滑窗。 | 在碰撞与速度矩测试下具所列二阶展开，且线性化碰撞算子在所用域上具有单射性及两个输运源的逆证书。[矩闭合条件](parts/kinetic_limit.texinc#L308) | 在同一碰撞归一中给出碰撞二次型、守恒量及应力和热通量的配对恒等式。[闭合推导](parts/kinetic_limit.texinc#L308) | 在同一窗口调用所列展开和碰撞逆。中心化尾界下，给定 \(D_{\rm kin}=o(\delta)\) 可参与联合读回。[矩与误差回读](parts/kinetic_limit.texinc#L366)（`thm:kinetic-joint-budget`） | **充分回读已证** |
| 追加 | **硬球 → 不可压缩 Navier–Stokes–Fourier 幂律联合极限**。固定近 Maxwell 制备与共同光滑窗，要求存在与 \(a\) 无关的 \(0<\beta<1,\kappa>0\)，使 \(\delta=a^\beta,\ R_a=a^{-\kappa},\ \mathbb E[N]a^2\sim\delta^{-1}\)，同时归一化矩在 \(L^\infty([0,T];L_x^1)\) 收敛。 | 中心化尾界下的充分条件为共同时间窗上 \(D_{\rm BG}+D_{\rm kin}=o(\delta)\)，指数及截断范围见定理。[联合误差条件](parts/kinetic_limit.texinc#L366) | 已证活动度制备、总比较复形和一粒子中心化尾界。全局 Maxwell 平衡子域给出实际联合极限的证明，覆盖 \(0<\beta<1/2\) 及任意固定 \(T,\kappa>0\)。[平衡子域的证明](parts/kinetic_limit.texinc#L438) 空间非均匀、宏观零场且相对 Maxwell 的一致扰动为 $o(\delta)$ 的合法制备也已取得相同的尖锐幂指数范围。[非平衡证明](parts/research_dynamics.texinc#L148) | 给定共同误差条件回读密度与速度。对平衡及所列宏观零场的合法制备，在原题 \(0<\beta<1\) 内，任意固定 \(T,\kappa>0\) 时，原联合极限恰在 \(\beta<1/2\) 成立。[误差门禁与平衡子情形](parts/kinetic_limit.texinc#L366)（`thm:kinetic-joint-budget`、`prop:kinetic-equilibrium-joint`） | **充分回读已证。平衡及所列零场扰动子域的原命题已证** |
| 追加 | **三维环面硬球玻尔兹曼大数据经典适定性**。每个光滑非负、速度快速衰减且质量、能量有限的初值。 | 同一解类中的局部经典解、合法重启、局部唯一性、统一正重启寿命及有限端点的延拓范数界。 | 在这些条件下，重合区间的唯一性给出最大解拼接，正寿命下界及范数界给出端点延拓。 | 保留所列局部与有限端点前提，得到原解类的全局存在、非负性及唯一性。[条件延拓回读](parts/kinetic_limit.texinc#L596) | **充分回读已证** |
| 追加 | **三维周期无外力 Navier–Stokes 全局光滑性**。任意 \(\nu>0\) 及光滑周期无散度初值。 | 同一初值解类中的局部经典解、合法重启、局部唯一性及有限端点的延拓范数界，重启寿命有统一正下界。 | 已证通量读数保持带符号的相互作用。在所列延拓条件下，局部解可沿相同压力规范拼接。[带符号通量](parts/kinetic_limit.texinc#L467) 沿一个坐标平移不变的全部光滑三分量初值已取得全时间解。[全局解](parts/research_dynamics.texinc#L130) | 在所列局部与有限端点前提下回读全局光滑速度与空间均值零的压力。[条件延拓回读](parts/kinetic_limit.texinc#L596) | **充分回读已证** |

各行的覆盖范围以所链接定理的假设、定义域和量词为准。带外力爆破题面的紧支条件施加于外力，速度统一紧支是附加题面条件。[爆破题面的适用范围](parts/targets.texinc#L157)

## 经典母命题 P=NP 的证明义务

**原命题待证。** 已证 $\mathrm P\subseteq\mathrm{NP}$。另一方向要求每个 $\mathrm{NP}$ 语言均有覆盖全部输入的确定性多项式时间判定机。经 Cook–Levin 归约，一份覆盖全部 3-SAT 的统一确定性多项式见证即可完成原命题回读。下列各步在证明索引中合计 183 条映射，均归属这一项母命题。[正式登记](proof-index.md#pnp) · [纯 Lean 原命题](lean/GAlgebra/Complexity.lean)

### 经 3-SAT 归约的二型 G-PDE 证明过程

- **消元、换位与容量回读。** 已证正交消元、换位代表和不交容量模型上的多项式判据。多项式容量回执结清原三列障碍。对每个固定指数，当前候选仍有可满足的误判输入，其误判语言与 3-SAT 具有相同的多项式判定难度。正式稿给出任意 3-CNF 到该域的统一变换与位界，Lean 证明该变换双向保持可满足性。全域多项式时间见证仍待证。在包目录运行 `lake env lean --run examples/SatReadback.lean` 可复验容量、反例与全输入变换的实例。[正式证明](parts/sat_readback.texinc) · [归约与回读](lean/GAlgebra/SatLift.lean) · [可执行对照](examples/SatReadback.lean)
- **剩余域的唯一解 G-PDE。** 已证原公式生成的差分初值问题有唯一解，并给出所有点值的最小翻转公式。在统一确定性多项式时间类中，该解的存在性与 \(P=NP\) 等价。整数最小割精确求解蕴含子域，按同号文字覆盖分支可求解一般输入并给出位界。整个剩余域的多项式求值仍待证。上述示例同时检验方程、最小割和受限赋值的独立距离。[正式证明](parts/sat_eikonal.texinc) · [Lean 唯一解](lean/GAlgebra/SatEikonal.lean) · [纯 Lean 点值求解器](lean/GAlgebra/SatEikonalCut.lean)
- **三阶表与指定格。** 三阶投影确定原公式的全部模型。一次单位子句更新后，指定的一格读出任意源公式的可满足位。对共用同一逐坐标合成运算的子句，可从空合取的全真表逐条多项式更新。覆盖所有源公式的统一多项式时间求值器待证。[单格归约](proof-index.md#proof-thm-pnp-one-cell) · [四面更新](proof-index.md#proof-thm-pnp-four-faces)
- **指定格的仿射消元与拼接。** 从原始子句提取局部奇偶方程，消元后在前后两侧共同的线性读数上拼接模型。共同读数的最大独立位数为 $q$ 时，求值成本为 $(N+2)^{O(1)}4^q$。对数交维数覆盖肯否两端。三部子句族在任意次序下均需指数多个显式读数。[求值定理](proof-index.md#proof-thm-pnp-affine-join) · [表示下界](proof-index.md#proof-prop-pnp-join-width)
- **从原子句回算辅助位。** 对三部公式改用变量翻转和 Horn 最小模型，可判定整族及任意单位约束。无环电路以递增新位名引入至多二输入的函数位时，可从实际子句逐位消去，再补回完整模型。在四个开关上加入六个与或门，任意元数的逐坐标一致运算只会共同选择一个输入。程序结合两种求值后，固定预算的未决肯定语言仍为 NP-完全。[四位投影约束](proof-index.md#proof-thm-pnp-gate-projection) · [修复与适用域](proof-index.md#proof-thm-pnp-wire-repair) · [未决域](proof-index.md#proof-thm-pnp-wire-residual)

- **原赋值的确定性编码。** 固定程序按预算读取描述并逐条验证原公式，方程的根唯一。对有 $n$ 个变量、位长为 $N$ 的任意可满足输入，已得 $2n\log_2\rho+O(\log(N+2))$ 位的直接描述，其中 $\rho>1$ 满足 $\rho^3=\rho+1$。独立变量对给出直接描述的匹配下界，同一族另有定长程序逐位输出全真模型。一般输入上，全部可满足公式的统一多项式预算仍待证。[预算方程](proof-index.md#proof-thm-pnp-witness-clock) · [确定性编码](proof-index.md#proof-thm-pnp-model-code) · [适用边界](proof-index.md#proof-prop-pnp-witness-limit)

- **汉明球求解与正交方向。** 对全部肯定与否定输入，确定性程序的位时间为 $(N+2)^{O(1)}(3/2)^{n+o(n)}$，$N$ 为原位长，$n$ 为实际变量数。放大一个原变量后，选中一行与某个模型的相同位比不同位多出超过 $n$ 位，即可按复制位的多数钉住原变量。每次能在统一多项式时间内做到这一点，等价于原命题。按未满足子句数选择会在任意源公式的归约像上钉错首位。[汉明球程序](lean/GAlgebra/SatHamming.lean) · [选择与原名回读](lean/GAlgebra/SatDirection.lean) · [母命题下的方向判据](proof-index.md#proof-thm-pnp-direction-choice)

- **可行选位的精确计数。** 从原始子句消元得到仿射方程，保留仍可违反的 $s$ 条子句。对任意原位钉值，计算其延拓数的成本为 $2^s\operatorname{poly}(N+|p|)$。它在 $s$ 为对数时给出两端多项式判定，并消去前述强制位反例的全部附加子句。固定阶相交和有严格适用界。对一对大小相同、答案相反的环，前 $L-1$ 阶违反数矩完全相同，第 $L$ 阶才有差异。读回原式边电荷的奇偶性可在多项式时间内判定这两类环。[计数与钉位](proof-index.md#proof-thm-pnp-affine-face-count) · [截断界](proof-index.md#proof-thm-pnp-bonferroni-limit) · [任意源公式的归约](proof-index.md#proof-prop-pnp-free-cubic) · [奇偶环](proof-index.md#proof-thm-pnp-cycle-moments)

- **窗口中的奇偶方程与可见坐标。** 直接从原子句提取小窗口，加入窗口投影共有的线性约束，并保留全部原模型及钉位计数。六变量窗口足以判定用九子句框架编码的任意简单符号图。一般输入可在逐子句容斥与逐可见坐标计数之间选择，固定宽度下时间为 $2^{\min(s,r)}\operatorname{poly}(N+|p|)$。$s$ 是剩余子句数，$r$ 是它们在全局仿射解空间上实际读到的维数。局部判读的固定宽度未决肯定语言为 NP-完全，完整计数程序有指数时间反例。[原名窗口](proof-index.md#proof-thm-pnp-window-hull) · [投影计数](proof-index.md#proof-thm-pnp-observed-rank) · [局部与全局的边界](proof-index.md#proof-thm-pnp-window-obstruction)

- **全局校验方程。** 全部 3-SAT 输入均可从原子句化为双位非零约束。Lean 核验唯一整数解及正性回读，正式稿给出子空间合并、四点修复和实际程序的位成本。在每条子句恰含三个不同变量且每个变量至少出现在三条子句中时，此处的字符程序实际求和 $2^{3m-n}$ 项。一般校验码即使每个固定大小的局部投影都自由，正性判定仍可承载任意 3-SAT。[全局正性](proof-index.md#proof-thm-pnp-syndrome-spectrum) · [压缩](proof-index.md#proof-thm-pnp-syndrome-fusion) · [原式下界](proof-index.md#proof-thm-pnp-syndrome-raw-domain) · [受限校验码](proof-index.md#proof-thm-pnp-syndrome-code-distance)

- **奇偶匹配、基态能量与父公式求值。** 指定标签奇偶向量后，终值正性等价于一次完美匹配。若线性方程剩 $d$ 个自由位，位成本为 $2^d\operatorname{poly}(N)$。无损表示对应图拟阵。原式还直接产生带符号自旋图，其基态在已付费的可定向亏格 $g$ 下可用 $4^g\operatorname{poly}(N)$ 判定。充分多的不交张成批次可证明全部校验目标为正。互补门同时写回后，边名各连接两个恰选一行的父公式可用一次匹配判定。[匹配回读](proof-index.md#proof-thm-pnp-parity-matching) · [图表示](proof-index.md#proof-thm-pnp-parity-graphic) · [自旋能量](proof-index.md#proof-thm-pnp-parity-spin) · [正性证书](proof-index.md#proof-thm-pnp-parity-support) · [父公式](proof-index.md#proof-thm-pnp-parity-parent)

- **带权原子句及父公式的最小割。** 固定权重可直接检验翻转，固定翻转可在多项式位时间求出使违反能量次模的最大子句支集。最小割给出该支集全部模型的二文字投影。匹配和原符号试探可另外剥离已经满足的行。已有由任意 3-SAT 构造的同时避开这些修复的原公式，其中否定像仍触发 $2^n$ 次奇偶向量试验。[带权零损失与最小割](proof-index.md#proof-thm-pnp-cut-energy) · [最大支集及二文字投影](proof-index.md#proof-thm-pnp-cut-projection) · [多数投影的覆盖下界](proof-index.md#proof-thm-pnp-cut-majority) · [部分赋值与匹配剥离](proof-index.md#proof-thm-pnp-cut-fixing) · [联合修复的剩余域](proof-index.md#proof-thm-pnp-cut-residual)

- **原公式的边界和部分赋值。** 精确的边界表保留每份外部赋值是否有延拓。闭邻域中的两位标志求出最大的自足赋值支集。一般输入还能归约成任一非空自足修复都必须覆盖全体变量的双连通公式。[边界表的逐赋值回读](proof-index.md#proof-thm-pnp-boundary-table) · [割点分解与位成本](proof-index.md#proof-thm-pnp-boundary-blocks) · [整立方体的延拓](proof-index.md#proof-thm-pnp-boundary-cube) · [局部最大支集](proof-index.md#proof-thm-pnp-scoped-fixing) · [非空修复的全支集归约](proof-index.md#proof-thm-pnp-fixing-support)

- **原变量代换与共同平移。** 短子句蕴含给出强制位和有符号等价，私有变量可逐赋值归结。各组子句的符号模式给出完整共同平移群。程序能恢复一类任意双位延拓的原式，并显式得到另一类零平移的剩余域。[二文字代换](proof-index.md#proof-thm-pnp-implication-quotient) · [私有变量消元](proof-index.md#proof-thm-pnp-private-resolution) · [共同平移群](proof-index.md#proof-thm-pnp-translation-quotient) · [同纤维双位延拓](proof-index.md#proof-thm-pnp-pair-fibre) · [无标签份额商](proof-index.md#proof-thm-pnp-share-inverse) · [零平移剩余域](proof-index.md#proof-thm-pnp-rigid-parity)

- **仿射纤维与联合回代。** 高斯投影逐外部取值检验同时固定的一组原文字。独立代表搜索自动生成固定值。三角仿射选择可精确回代多个末端子句，固定子句数或控制实际中间表时可计入多项式预算。[仿射投影与钉位](proof-index.md#proof-thm-pnp-affine-fibre) · [独立代表及最小核心](proof-index.md#proof-thm-pnp-affine-transversal) · [环编码的原式恢复](proof-index.md#proof-thm-pnp-affine-ring) · [三角选择的回代](proof-index.md#proof-thm-pnp-affine-cascade) · [多子句联合回代](proof-index.md#proof-thm-pnp-boolean-pullback) · [满秩核心的模型数](proof-index.md#proof-thm-pnp-witness-span)

六个等价分型场各有原公式的双向回读。一、二、三甲、四甲已有统一多项式求值，三乙与四乙在未决域上互补。自动找到使每条违反面的纤维余维至多一的共同方向后，可用高斯消元区分两端。[六个分型方程](proof-index.md#proof-thm-pnp-six-field) · [乙型与原命题](proof-index.md#proof-thm-pnp-six-separator) · [共同方向的自动求解](proof-index.md#proof-thm-pnp-six-directions) · [整族判定与维数边界](proof-index.md#proof-prop-pnp-six-directions-limit)

共同仿射坐标能否把每个秩至多三的局部表准确还原为二元约束，已有完整的多项式识别。对没有共同坐标基的三元不全等分量，整体二次能量可以判否，缺边检验还可以写回等式并恢复原模型。任意固定秩的逐行观测即使全部仿射张满，剩余阈值仍与判定任意原始 3-SAT 等价。即使每个分量再允许补入任意固定条数的 NAE，正定检验的未决域仍可承载任意原式。[共同坐标的完整识别](proof-index.md#proof-thm-pnp-median-frame) · [固定观测秩的阈值等价](proof-index.md#proof-thm-pnp-median-girth) · [整体能量与写回](proof-index.md#proof-thm-pnp-median-energy)

六行等式写回和至多两点的共享边界已判清上轮的 112、120 行原式，并覆盖规模增长的三点连通等式网。割多面体零面给出两种乙型的精确根。在九度高围长的实际未决域，严格正定的二阶矩和所有相容的三位边缘仍可与任意原问题并存。[双端边界与六行写回](proof-index.md#proof-thm-pnp-port-fibre) · [割多面体零面](proof-index.md#proof-thm-pnp-port-cutface) · [严格正定的未决域](proof-index.md#proof-thm-pnp-port-residual)

私有投影在同一边界上取交，可恢复单个三位观测读不到的四位奇偶约束。两个 4096 子句的环面输入均从原式回放。任意固定的高围长及九度正定矩承诺内也有可解的两种乙型。另有无解族使任意小表边界选择都留下高秩的非线性分量。[投影与最细直和](proof-index.md#proof-thm-pnp-affine-port-factors) · [四端奇偶与平方和](proof-index.md#proof-thm-pnp-affine-port-parity) · [正定矩承诺内的可解族](proof-index.md#proof-thm-pnp-affine-port-girth) · [任意边界的秩下界](proof-index.md#proof-thm-pnp-affine-port-limit)

从原子句检索四点分隔再合并边界，可在所有母名均为九度的高围长输入上恢复两种乙型。部分无解输入的普通归结反证需要指数长度，奇偶父方程仍可在多项式位时间内求解。加入该程序后的剩余域仍接受任意 3-SAT 的归约。[五块求值与原字拼接](proof-index.md#proof-thm-pnp-separator-evaluation) · [全九度高围长的可解族](proof-index.md#proof-thm-pnp-separator-regular) · [普通归结的宽度与长度下界](proof-index.md#proof-thm-pnp-separator-width) · [五块求值后的实际剩余域](proof-index.md#proof-thm-pnp-separator-limit)

对单个超限五块，固定自满足部分字后重新检索原名图，可读出第一次分袋时尚不能取得的奇偶父方程。全九度、任意固定高围长和五点连通同时成立时也有两端可解族，剩余域仍承载任意 3-SAT。[删行后重算法空间边界](proof-index.md#proof-thm-pnp-return-field) · [五点连通未决域的两端回读](proof-index.md#proof-thm-pnp-return-connected)

对同一原式按割的侧大小保留最小代价，可在低代价割数受限、或能付费化为森林的输入上求出两端。仿射三元系给出此前未决的有解与无解族。每点只有十个例外的近常权割阈值仍可承载任意 3-SAT。[基数与割代价的场根](proof-index.md#proof-thm-pnp-balanced-field) · [低代价割与森林的统一求值](proof-index.md#proof-thm-pnp-balanced-evaluate) · [仿射三元系中的两乙根](proof-index.md#proof-thm-pnp-balanced-steiner) · [近常权割的全域边界](proof-index.md#proof-thm-pnp-balanced-limit)

对同一外部字保留成对自旋的最低值，可用整数递推精确检验。即使所有两位合并都失败，一组共享符号的多数位仍可把原式回读到二十七个坐标。三组等大且每对至多出现一次时，正文给出保证多数回读的精确缺行界，以及高围长九度原式上的局部边界。[两位最优关系的整数判据](proof-index.md#proof-thm-pnp-fold-envelope) · [多数纤维与缺行的精确界](proof-index.md#proof-thm-pnp-majority-round) · [无共同截面的两乙原根](proof-index.md#proof-thm-pnp-majority-latin) · [九位与十位的局部边界](proof-index.md#proof-thm-pnp-fold-limit)

统一本地平手偏好后，可以同时删字并按原位长控制步数。向剩余名字传递的整数场可在高围长九正则条带上求出两端，在扩张图上任意次序仍会遇到指数多个场。全零是唯一一错字、其他低能字两两相对距离接近一半时，判零仍与一般 3-SAT 等价。[共同下降与联合翻转](proof-index.md#proof-thm-pnp-joint-settle) · [外部场的精确续接](proof-index.md#proof-thm-pnp-exterior-transfer) · [高围长条带的两端](proof-index.md#proof-thm-pnp-exterior-strip) · [任意次序的外部场下界](proof-index.md#proof-thm-pnp-exterior-limit) · [唯一一错原字与判定](proof-index.md#proof-thm-pnp-isolated-word)

任意原式的模型数可读为三次布尔相位的带符号根值。三次项支撑互不相交，二次耦合只需五点以内的路径。在连通、所有名字正反均出现的输入上，逐外部字的截面秩对每种行分解都可超多项式；已有相消与删行可在部分原式上直接取得根值。[五点路径三次相位](proof-index.md#proof-thm-pnp-cubic-source) · [带符号场的截面秩](proof-index.md#proof-thm-pnp-cubic-transfer) · [仿射降次的最小余维](proof-index.md#proof-thm-pnp-cubic-sections) · [连通相位的全域边界](proof-index.md#proof-thm-pnp-cubic-grid) · [非零场与原模型投影](proof-index.md#proof-thm-pnp-cubic-support) · [任一次序的非零场障碍与奇偶修复](proof-index.md#proof-thm-pnp-cubic-parity-grid)

每份原公式都有保计数的二次约束表示。消去公共平移后，可从交叉系数恢复有限域乘法。在固定余维的 Frobenius 二项式族上，稀疏迹判据统一读出肯否两端。若倒数项的迹可消去，在所证线性化右端上还可通过一个二次字符在任意余维精确计数。余维一时，每个非零组合的极化秩均为 $2r-2$，依然同时容许 $2^r$ 与零个原模型。[保计数的二次约束与公共平移](proof-index.md#proof-thm-pnp-quadratic-source) · [字符计数与秩阈值](proof-index.md#proof-thm-pnp-quadratic-characters) · [有限域乘法恢复](proof-index.md#proof-thm-pnp-quadratic-field) · [固定余维的稀疏迹判定](proof-index.md#proof-thm-pnp-quadratic-trace) · [不限余维的二次迹计数](proof-index.md#proof-thm-pnp-quadratic-parameter) · [余维一的正反端](proof-index.md#proof-thm-pnp-quadratic-sharp)

极化的中心代数给出域乘法与平方零分量。域乘积允许任意跨分量仿射耦合，每个目标都有奇数个约化原像。平方零分量可以同时给出肯否两端。有符号颜色至多出现两次时可用完美匹配统一判定，放宽至三次即足以表示任意原式。[极化的中心代数](proof-index.md#proof-thm-pnp-polar-centroid) · [域乘积的奇数原像](proof-index.md#proof-thm-pnp-polar-field-product) · [平方零层的联合写回](proof-index.md#proof-thm-pnp-polar-dual-layer) · [平方零乘法的全域归约](proof-index.md#proof-thm-pnp-polar-dual-universal) · [有限秩奇偶约束](proof-index.md#proof-thm-pnp-polar-observation-closure) · [两次观测的匹配判定](proof-index.md#proof-thm-pnp-polar-observation-matching) · [三次观测的全域归约](proof-index.md#proof-thm-pnp-polar-three-occurrences)

整数格与单位盒的交保留每个原模型。等模列基及删去固定数目坐标后等模的系统可统一判定。对一般原式，所有二坐标投影都相容，或每个原字都只差一个坐标越界，仍足以表示全部 3-SAT。[原模型与整数单位盒](proof-index.md#proof-thm-pnp-box-source) · [整数格的精确坐标像](proof-index.md#proof-thm-pnp-box-lattice) · [有理盒的多项式位判定](proof-index.md#proof-thm-pnp-box-rational) · [等模列基与定数删列](proof-index.md#proof-thm-pnp-box-equimodular) · [二坐标投影的界限](proof-index.md#proof-thm-pnp-box-pair-barrier) · [单个越界坐标的归约](proof-index.md#proof-thm-pnp-box-one-defect) · [三倍重数的原式证书](proof-index.md#proof-thm-pnp-box-residue)

三个私有选择可投影为外部宽三子句，首真观测经改名与取补仍可恢复原式。整格的单温度热读数以常数误差分出原模型为空或非空。目标余类稀疏时可用素数筛判清；另一族原式用 $O(d)$ 个子句比较两个 $d$ 位字，每个阶小于 $2^d$ 的有限加法群都留下虚假的肯定读数。[私有选择的宽三投影](proof-index.md#proof-thm-pnp-choice-blocks) · [无标记的首真观测](proof-index.md#proof-thm-pnp-choice-inverse) · [原行传播证书](proof-index.md#proof-thm-pnp-choice-replay) · [整格最低能量](proof-index.md#proof-thm-pnp-choice-energy) · [单温度的热转移](proof-index.md#proof-thm-pnp-choice-heat) · [目标余类的稀疏求解](proof-index.md#proof-thm-pnp-choice-quotient) · [有限群的区分界](proof-index.md#proof-thm-pnp-choice-collision)

互补文字的最小割给出原二次能量的下界，隐含的整张最小割面可用二文字蕴含检验。初始双倍割差为 $g$ 时，至多用 $O((d+1)2^g)$ 次割计算判定；所有输入仍可编码到割差线性的族。另从已核验的钝角超基求得整格最低点，并以九个原位证明任意正对角度量下都可能不存在这种基。[原式与整格的二次能量](proof-index.md#proof-thm-pnp-roof-source) · [互补割的整张最小面](proof-index.md#proof-thm-pnp-roof-face) · [持续钉位与割差预算](proof-index.md#proof-thm-pnp-roof-gap) · [长复制链的两种端点](proof-index.md#proof-thm-pnp-roof-wires) · [线性割差的全域归约](proof-index.md#proof-thm-pnp-roof-deficit) · [钝角格的最低点](proof-index.md#proof-thm-pnp-roof-voronoi) · [正对角度量的超基障碍](proof-index.md#proof-thm-pnp-roof-obstruction)

三色位点在影点覆盖下可逐连通分量化为两份二文字系统的并。检验这个并的精确二文字外包后，允许在至多两个共享坐标上回传完整端口表，按每袋的未消相位支付位成本。即使顶点两侧均为匹配，剩余情形仍可编码任意 3-SAT。[三色位点的运输与钉位](proof-index.md#proof-thm-pnp-palette-source) · [影点覆盖的相位下降](proof-index.md#proof-thm-pnp-palette-shadow) · [二文字并的精确识别](proof-index.md#proof-thm-pnp-palette-union) · [共享双坐标的袋求值](proof-index.md#proof-thm-pnp-palette-bags) · [两侧匹配的全域归约](proof-index.md#proof-thm-pnp-palette-matching) · [无界相位的连通原式](proof-index.md#proof-thm-pnp-palette-shared)

始终有解且每个二位投影都满的三位子域，单个同色边值仍能编码任意 3-SAT。单自旋消元可恢复任意宽排除行，四端奇偶门可在无界公共接口上统一写回。[三位边值的全部关系](proof-index.md#proof-thm-pnp-interface-three) · [任意宽不全等消元](proof-index.md#proof-thm-pnp-interface-elimination) · [同法向排除余类](proof-index.md#proof-thm-pnp-interface-cosets) · [始终可行的三位格](proof-index.md#proof-thm-pnp-interface-switch) · [无界奇偶接口](proof-index.md#proof-thm-pnp-interface-parity) · [紧行数时钟与原式回放](proof-index.md#proof-thm-pnp-interface-clock)

给定逐行二维场可直接回读原模型。三维六方向即能为任意原式提供精确的逐行向量场，布尔整核仍保留母命题难度。低重数平衡行与整数能隙证书给出两端的确定性求解域。[二维相反对回读](proof-index.md#proof-thm-pnp-gram-plane) · [六方向相等线](proof-index.md#proof-thm-pnp-gram-wire) · [三维整核全域等价](proof-index.md#proof-thm-pnp-gram-universal) · [四面识别与匹配](proof-index.md#proof-thm-pnp-gram-matching) · [整数最少违行](proof-index.md#proof-thm-pnp-gram-minimum)

四个已证型上卷为肯否入口，三乙与四乙上卷为可识别余域。区间场的最优残差具有精确离散谱。无环单规则头可用两条不交路径判清，反链合并还覆盖固定超额行数，单个多规则头在一般情形仍能编码任意原式。[六型上卷与写回](proof-index.md#proof-thm-pnp-interval-roll) · [区间场的精确谱](proof-index.md#proof-thm-pnp-interval-spectrum) · [双路径完全判据](proof-index.md#proof-thm-pnp-interval-paths) · [避路与最大可行集](proof-index.md#proof-thm-pnp-interval-avoid) · [反链合并与超额行数](proof-index.md#proof-thm-pnp-interval-frontier) · [两种无环全域归约](proof-index.md#proof-thm-pnp-interval-universal) · [共同半整数内点](proof-index.md#proof-thm-pnp-interval-half)

两锚的四点距离场与原区间根精确等值。近远边奇偶及两端口最短路可求含环图的精确残差。即使随附真度量具有一致正间隔、原行距离恰相加且满足全部整数权 hypermetric 不等式，统一的布尔端点求解仍与母命题等价。[四点距离场的变分等值](proof-index.md#proof-thm-pnp-metric-projection) · [近远边的精确半径](proof-index.md#proof-thm-pnp-metric-parity) · [两端口的最短路复合](proof-index.md#proof-thm-pnp-metric-glue) · [七状态锐间隔](proof-index.md#proof-thm-pnp-metric-seven) · [对径整数权不等式](proof-index.md#proof-thm-pnp-metric-hyper) · [真度量随附的全域归约](proof-index.md#proof-thm-pnp-metric-proper)

由仓库根目录运行 `python scripts/pnp_median_frame.py source.cnf --receipt receipt.json`，可从原始 DIMACS 计算共同坐标并保存肯定或否定回执。在 Lean 包目录用 `lake env lean --run examples/MedianReplay.lean ../receipt.json --gate` 核验同一原式及冻结分型。直接从原子句试整体能量写回，可在根目录运行 `python scripts/pnp_nae_energy.py source.cnf`。

从原 DIMACS 运行 `python scripts/pnp_nae_ports.py source.cnf` 可执行端口和共享边界求解，在 Lean 包目录用 `lake env lean --run examples/PortReplay.lean --gate source.json` 可复验给定的原字或局部推论证书。`python scripts/pnp_pair_moments.py source.cnf --matrix moments.json` 在九度高围长适用域内输出母坐标矩阵、共同分母和原物理位的复制映射。

从原始三文字 DIMACS 运行 `python scripts/pnp_affine_ports.py source.cnf` 可执行边界取交和仿射直和求值。在 Lean 包目录用 `lake env lean --run examples/AffinePortReplay.lean --gate source.json` 可复验原赋值或经局部蕴含得到的奇偶反证。

从原始三文字 DIMACS 运行 `python scripts/pnp_separator_blocks.py source.cnf` 可检索五块、恢复私有延拓并求解共同边界。 在同一原输入上运行 `python scripts/pnp_recompute_blocks.py source.cnf` 可在部分字写回后重新检索剩余图。

`python scripts/pnp_balanced_cuts.py source.cnf` 从普通 DIMACS 求割代价场，输出 SAT、UNSAT 或 UNRESOLVED。

`python scripts/pnp_spin_folds.py source.cnf` 检验两位最优关系。`python scripts/pnp_majority_cells.py source.cnf` 还检验整组多数。两个入口均从普通 DIMACS 输出 SAT、UNSAT 或 UNRESOLVED。

`python scripts/pnp_exterior_fields.py source.cnf` 用共同下降、联合翻转与外部场输出 SAT、UNSAT 或 UNRESOLVED。`python scripts/pnp_one_violation.py source.cnf output.cnf --strength 2` 把同一判定写成唯一一错的等价实例，距离参数是至少为二的预定整数。

`python scripts/pnp_cubic_phase.py source.cnf` 求模型数或报告超限。`--bounded-wires` 选择五点路径的保计数表示，`--connected-frame` 生成连通输入并只回读原判定位。

`python scripts/pnp_quadratic_fibres.py source.cnf` 从未标注的原子句恢复二次约束和域乘法。程序返回可证的肯否位，有精确计数时同时输出该数，一般迹表默认检验参数余维至二，可消去倒数项的二次迹计数适用于任意余维。

`python scripts/pnp_ring_fibres.py source.cnf --decision --witness` 从原子句恢复极化分量，给出可判的根值并输出可提升的原赋值。`python scripts/pnp_dual_numbers.py source.cnf output.cnf --three-occurrences` 把任意原式转换成每个有符号观测至多出现三次的平方零方程，再以唯一延拓的门写成原子句。

`python scripts/pnp_lattice_fibres.py source.cnf --witness --certificate proof.json` 从原式恢复整数单位盒，肯定端可输出原赋值，模三矛盾可输出否定证书。用 `lake env lean --run examples/IntegerBoxReplay.lean proof.json` 从原行回放证书。`python scripts/pnp_dual_numbers.py source.cnf output.cnf --one-defect` 生成每个原字都具半整数提升和单个越界坐标提升的平方零方程。

`python scripts/pnp_choice_projection.py source.cnf --witness --certificate choice.json` 从原行投影私有选择，肯定端输出原字，否定端可生成原子句传播证书。用 `lake env lean --run examples/ChoiceReplay.lean choice.json` 回放。`python scripts/pnp_syndrome_collision.py 16 compare.cnf` 生成有限群区分界的原式。整数盒入口可用 `--quotient-primes` 与 `--filter-modulus` 指定最终余类筛的范围。

`python scripts/pnp_roof_cuts.py source.cnf --witness --certificate proof.json` 在原式上计算互补割。`--box` 改用同一原式的整格能量，`--split` 按原变量钉位后求解各分量，`--cut-limit` 限定流计算总数。`python scripts/pnp_voronoi_frame.py source.cnf --witness` 检验可从原式取得的钝角超基；可用 `--frame frame.json` 提供另一个整数原点、按向量列出的基及正权，程序核验原方程和格饱和性。

`python scripts/pnp_palette_fibres.py source.cnf --witness` 从原行恢复三色位点并求有符号的相位边值。`--budget` 限定每个扇区和每袋的选择数；肯定端可返回原 SAT 字。`--from-sat` 将任意原式直接编译为两侧匹配图，`--exact` 用覆盖全部相位的预算求其精确根值。

`python scripts/pnp_matching_boundary.py source.cnf --witness` 从原色图读取共享自旋、三位私域和奇偶约束。`--from-sat` 编译任意原三文字公式，`--exact` 允许不受中间行数上限约束的精确消元。`--ports 000` 读取总可行子域的指定同色边值，其结果等于原式的可满足位。

`python scripts/pnp_spin_gram.py source.cnf --budget 1024` 从原公式生成四项平衡方程，核验六方向场并在给定限额内求布尔整核。`--write-field chart.json` 可导出方程和整数向量。`--read-field chart.json` 逐项对照原式重建的方程并核验外部场。

`python scripts/pnp_interval_field.py source.cnf --compile one-head --budget 1024 --witness` 从原公式构造区间边值系统并按预算求根。`--compile depth-one` 生成深度一的等价系统。`--radius` 计算预算内的精确最小残差。

`python scripts/pnp_hypermetric_field.py source.cnf --cnf output.cnf --distances metric.json` 从原式构造带对径端口的区间系统及以 1/768 为单位的整数距离表。

## 已证的补充核验

- **原命题取得新见证的范围。** 二元哥德巴赫和勒让德的精确计数在每个充分大的二倍尺度上各有正比例的输入达到显式量级。无外力三维周期流对沿一个坐标平移不变的任意光滑三分量初值有全局解。硬球制备在零宏观场、相对 Maxwell 的扰动以一致范数为 $o(\delta)$ 时，对任意固定 $\kappa,T>0$，在原题的 $0<\beta<1$ 中恰当且仅当 $\beta<1/2$ 有实际联合极限，允许空间非均匀。[素数正比例见证](parts/research_arithmetic.texinc#L25) · [三分量流体](parts/research_dynamics.texinc#L130) · [非平衡硬球制备](parts/research_dynamics.texinc#L148)
- **前三族。** 26 个母题中，8 项对所列原问给出肯定答案，3 项由反例回答，15 项取得所列回读或指定域内的证明。第 4 项覆盖连续射影距离。第 15 项给出含退化和过量相交的枚举基础。第 16 项分别登记代数曲线和极限环的范围。[第 4 项](proof-index.md#fos-04) · [第 15 项](proof-index.md#fos-15) · [第 16 项](proof-index.md#fos-16)
- **前三族的十五项事件。** 8 项 A、3 项 B、4 项 AB。三个 B 型各有四态模型的完整回执。十五个母题在原对象上取得 12 项双向等价、2 项精确读数，第 8 项沿用已有回读。BSD 的尺度条件逐条椭圆曲线取见证，三维周期流逐个初值取全时间残差见证，Hodge 在固定簇、嵌入、余维后对全部类共用一个有限次数上界。[BSD](proof-index.md#event-27) · [周期流](proof-index.md#event-26) · [Hodge](proof-index.md#event-24)

- **经典纤维的独立 G-PDE 判据。** 实际预解式给出唯一热解。TPH 高阶正交估计覆盖全部正权，完整能量已覆盖 \(\varepsilon\ge1/2\)。定理 7.35 给出全体整数的高阶 Gram 余项统一迹范数界。若每个 \(0<s<1/2\) 的低阶带符号合成具有一致窗口能量界，这一判据也给出 \(\pi_\zeta\)。[实际热解](parts/spectral_moments.texinc#L1359) · [窗口估计](parts/spectral_moments.texinc#L2213)
- **有限算术。** 独立轮廓计数和临界线符号证书核验 \(0<\Im\rho\le1270\) 的 \(871\) 个零点均为临界线单零点。同一窗口给出 \(99<p/q\le715716\) 的半径下界 \(\operatorname{rad}S_{p,q}\ge M_{p,q}^{-1}\)。[有限零点证书](parts/zeta_window.texinc#L284) · [窗口覆盖的方向](parts/zeta_window.texinc#L315)
- **分型引理。** 已证的算术局部估计、周期协变界与动力学误差界，按各自的假设和 TeX 标签核对。[证明索引](proof-index.md)

## 复核

工具链固定为官方 Lean 4.36.0，直接官方基础模块为 \(\texttt{Init}\)，Lake 外部包依赖表为空。
秩一模块以有限 Euler–Gamma 算术近似定义各阶系数，并证明两个矩序列的极限谓词等价。正文给出实际 \(\xi\) 的一份系数实现，Lean 即可由此构造平凡特征与其对偶的两个实现。级数除法和有限多项式配对随后给出矩恒等式。[系数实现](lean/GAlgebra/TrivialFiber.lean#L372) · [两个因子的构造](lean/GAlgebra/TrivialFiber.lean#L387) · [TeX–Lean 映射](proof-index.md)
离散主丛的自由传递作用、边运输、有序复合和同端点运输等价已给出完整 Lean 推导。总算子的组合缺陷、分量差商和对偶测试共用同一运输。
附录的有限路径映射给出终点测度、所有加法测试的配对、门禁保持、商上二次推前和代价最小性的完整 Lean 推导。
配套索引按实际声明类型标明 Lean 核验的结论及正文承担的实复分析、Hilbert 完备和连续 PDE 论证。[证明索引](proof-index.md)

在仓库根目录运行 `python -B audit/check_mapping.py`，可核对正式稿、首页与索引的 44 个编号、逐项锚点、模型覆盖数，以及正文引文、Lean 传递导入和映射。加 `--write` 可同步生成首页分类表、索引和附录。持有三份汇编时加 `--source-dir .\res`，或指定它们的实际目录，脚本会核验文件摘要、原稿成员及引用行段。
在仓库根目录运行 `python -B audit/check_obligations.py`，可核对本页十四行与判定文章的结项类型、基础谱 44 项、另列的 $P=NP$ 母命题及其证明步骤、35 条事件登记、23 份模型回执及构建输入指纹。运行 `python -B audit/check_documentation.py --check-archive` 可另外比对发布时的文档审计指纹。日常校对链接与文章格式时，运行同一命令并省略 `--check-archive`。[原十四项汇总](../src/markdown/1795691852770_跨域证明的完备性判定：求解在G母体与回读处的证毕.md#35-汇总) · [义务验收](../audit/check_obligations.py) · [文档复核](../audit/check_documentation.py)

在 Lean 包完成构建后，从仓库根目录运行 `python -B audit/check_physics.py` 重放五份物理回执，运行 `python -B audit/check_remaining.py` 重放逻辑等四族的十五份回执。两者均验证相反断言被拒绝，可用 `--package` 指定独立副本。[物理复核](../audit/check_physics.py) · [十三个母题的复核](../audit/check_remaining.py)
以下命令在本页所在的 Lake 包根目录运行。独立复核可将 `lean/`、`examples/`、`lean-toolchain`、`lakefile.toml` 与 `lake-manifest.json` 复制到 `out/` 下的新目录再执行。

```powershell
lake build
lake env leanchecker GAlgebra
lake env leanchecker GAlgebraPlus
lake env leanchecker Audit
lake env lean lean/Audit.lean
```
统一审计入口核对实际映射的声明和公理。算术主线及附录的有限零点核验由同一构建复核，算术主线的 Lean 导入闭包独立保持。[构建与核验记录](../LEAN_BUILD_REPORT.md)

## 纯 Lean 求解与理论对照

在此目录运行下列命令。求解、正向重算、按正规方程逆序核验和内核证书共用 Lean 定义。数学代码可直接 `import GAlgebraPlus`。原有 `GAlgebra` 声明继续使用原来的全名。[类型化输入](lean/GAlgebra/PlusInputs.lean) · [搜索与回放](lean/GAlgebra/PlusSearch.lean) · [对照定理](lean/GAlgebra/PlusTheory.lean)

例如，下式从给定的极向输入及三个权推出存在一张满足数学端点条件的图册。配套 Lean 示例还直接表达了全次数原子读数、秩一截断否决、素数纤维及联合尺度余量。[两族直接表达与推导](examples/Correspondence.lean)

```lean
import GAlgebraPlus
open GAlgebra GAlgebra.Plus

example : ∃ c, (Task.poloidal 1 2).chart = .ok c ∧ EndpointSpec c.endpoint [56,80,96] :=
  (task_accepts_iff (.poloidal 1 2) [56,80,96]).mp curl_certified.1
```

~~~powershell
lake build
lake env lean examples/Correspondence.lean
$hit = lake exe gplus solve examples/curl.json | ConvertFrom-Json
lake exe gplus verify examples/curl.json $hit.certificate
lake exe gplus export examples/curl.json $hit.certificate ../out/plus/curl
lake env lean ../out/plus/curl/Proof.lean
lake env lean --run lean/CheckPlus.lean examples ../out/plus-test
~~~

`Task.chart` 核对输入合法域，再计算目标、列、符号与独立门禁。`task_accepts_iff` 证明从原输入计算出的布尔验收与数学命题 `EndpointSpec` 双向等价。`orthogonal_energy` 对任意有限行族证明一步正交投影的能量恒等式。`checked_readback` 将经过反向复验的端点与同一输入的母体提升、正向回读复合。开放的解析前提随证书的 `normal.premises` 保存。[正式稿中的推导](parts/plus_engine.texinc) · [声明与覆盖范围](proof-index.md)

| 原输入 | Lean 中的对照及其覆盖域 |
| --- | --- |
| [谱型矩](examples/moments.json)及[秩一截断](examples/xi.json) | 有限矩生成两张局部化矩阵并作精确消元。完整有限原子测度选择 `degree: "all"` 时，`atomic_readback` 从验收推出对任意有理值测试的两种平方和非负。实多项式的插值论证在正文。实际零截断的两项矩为 $2/15,19/135$，`xi_zero_cutoff` 用负门禁排除该截断的任意权向量。 |
| [Möbius 带符号窗口](examples/packets.json) | 由整数幂比较构造二进有理包围，按实际符号求和。`signed_enclosure` 证明逐项上下端对有限和的传递。每份证书列出尺度与指数。 |
| [加性素数纤维](examples/prime.json) | 对偶数和、双素数窗、整数偏移元组与相邻平方窗调用原有 `trialPrime`。`prime_support_iff` 对照有限支撑的正性和素数存在性。 |
| [周期半径](examples/period.json)及[极向旋度](examples/curl.json) | 从同一中心、逆界及尾界构造六次半径多项式。`bernstein_lower` 证明任意次数有理 Bernstein 平均的区间下界。极向实例的权为 $(56,80,96)$，`curl_interval` 对每个有理 $1\leq X\leq2$ 给出原旋度因子的下界 $56$。 |
| [动理学联合尺度](examples/kinetic.json) | 对两项实际误差上端在同一闭区间检验幂指数。`kinetic_interval` 将右端的正余量传到整个区间。共同窗和中心化尾由原任务提供。 |
| [有限端点延拓](examples/restart.json) | 从范数上界多项式与指定寿命核验整段时间窗。`restart_crosses` 把寿命门禁还原为越过原端点的严格不等式。实际局部存在、唯一性与可重启性依原定理取用。 |

`solve` 的 `--rounds` 给出轮数，`--order` 给出单轮词长，`--basic` 只用原图册。`--prior ID` 先复验同型父证书，再在新输入上独立求解。`--proposal FILE` 接收一个 JSON 算子名称列表，使用同样的严格下降检查。两种访问过程按当前压力与延迟信用排序，记录增益、混合权、端点、每个分量的差商和信用。旧列空间的正交余项可排除旧域，完整图册成功后才登记可复用的扩张规则。

`accepted` 表示列等式、符号及门禁全部通过。`excluded` 的范围见 `decision_scope`，其中 `old-column-span` 指旧列张成的空间。`undecided` 表示当前预算或图册未得证书。默认的 SHA-256 对象库位于仓库的 `out/plus/certificates/`，可用 `--store DIRECTORY` 指定目录。导出的 `Proof.lean` 内含原始类型化输入与见证，内核重新构造图册，同时核验端点、分型路径命中及数学对照。历史格式相同的证书可直接通过 `verify` 复算。

理论来源的逐条索引给出 `chat.txt` 与三份汇编的登记、使用的原稿行段和正式稿标签。[来源登记](sources.json) · [原稿定位](proof-index.md#plus-内化构造的原稿定位)
