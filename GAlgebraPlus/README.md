# GAlgebraPlus 数学结构与核验

<a id="galgebraplus"></a><a id="研究族与验收范围"></a>

按对象进入 [45 项研究对象证据索引](proof-index.md#研究对象证据索引)，按正文编号或标签进入 [定理与声明映射](proof-index.md#定理构造与核验范围)。每条 Lean 声明可分别打开源码、`#check` 完整类型与 `#print axioms` 输出。TeX 一栏定位正式稿的数学论证及其解析输入。

<a id="已证的补充核验"></a>

## 秩一回读

第 8 项同时涉及素数计数与零点读数。秩一特化见正式稿定理 7.40（`thm:grh-family-readback`）。对应的两个 Lean 声明分别给出有序环中的倍数等价，以及从全族矩界到 `zeta.goal` 的回读。[第 8 项](proof-index.md#fos-08) · [TeX 定理与证明](parts/grand_riemann.texinc#L231) · [尺度等价](lean/GAlgebra/GrandRiemann.lean#L142) · [回读源码](lean/GAlgebra/GrandRiemann.lean#L150)

```lean
import GAlgebra.GrandRiemann

#check GAlgebra.grh_trivial_moment_scale
#check GAlgebra.grh_trivial_moment_readback
#print GAlgebra.grh_trivial_moment_scale
#print GAlgebra.grh_trivial_moment_readback
#print axioms GAlgebra.grh_trivial_moment_scale
#print axioms GAlgebra.grh_trivial_moment_readback
```

`familyWitness` 量化每个 `k : Nat`、`π : Rep (k + 1)` 和 `p : Test`。`readback` 接收经典纤维上的两条矩不等式并返回 `zeta.goal`。两者都在定理的参数表中。[完整类型](../LEAN_BUILD_EVIDENCE.txt#L4159) · [两个声明的公理输出](../LEAN_BUILD_EVIDENCE.txt#L6218) · [算术系数与矩读数](lean/GAlgebra/TrivialFiber.lean#L418)

## 前提与证据字段

在 [机器映射](proof-map.json) 中按 `mother` 编号或 `project_obligation.id` 定位对象。下列字段均位于 `layered_status`。

- `formalization_scope` 列出八族各对象主映射中的 Lean 声明。PNP 的该字段涵盖目标定义、包含关系与等价重述。沿 `evidence_refs` 中的正文标签查找对应映射的 `lean` 列表，可查阅各条关联声明。
- `given_premises` 摘列调用时给定的前提，空数组表示未单独摘录。完整参数和量词见各声明的实际类型。
- `discharged_premises.lean` 和 `discharged_premises.tex` 分别引用相关 Lean 定理和正文标签。具体消去了哪些前提，以相应证明项和正文推导为准。
- `open_logical_obligations` 列出向所登记的目标推广时仍需证明的数学事项。具体系统的观测或实例要求列在 `cross_validation_status.requirements`，事件凭据要求或搜索超时等运行记录列在 `implementation_status`。

第 20 项的 `coercive_step` 接收 `coercive`、`bounded`、`positive`，返回有理数上的一步不等式。正文定理 `thm:research-boundary` 在非零实 Hilbert 空间上由强制性与有界性推出唯一解和范数界。`thm:research-metric-boundary` 取完备度量空间、稠密试验域和闭约束，从同时有限网见证可回读共同解。[Lean 类型](../LEAN_BUILD_EVIDENCE.txt#L869) · [公理输出](../LEAN_BUILD_EVIDENCE.txt#L5317) · [强制双线性型](parts/research_dynamics.texinc#L47) · [同时有限检验](parts/research_dynamics.texinc#L481)

<a id="验收标准"></a>

<a id="证明链"></a><a id="证明世界观内蕴得证与分层验收"></a>

## 母体前提与正向回读

固定输入、定义域和量词。对于 $\pi:M$ 与 $D:M\to P$，证明项为 $D(\pi):P$。需要额外前提的回译和消去分别见对应声明。[证明图与前提消去](proof-index.md#proof-thm-proof) · [任务商](parts/g_pde_chain.texinc#L32)

<a id="整体证明义务完成进度表"></a>
<a id="原十四项证明义务进度表"></a>

## 原十四项的题面与证据

最后一列按正文标签定位对应声明。有限端点的条件延拓位于正文的 remark 环境，直接链接该段论证。[题面与量词](parts/targets.texinc#L145)

| 归属 | 原命题与量词 | 回读前件 | 母体内容及覆盖域 | 回读或精确读数 | 证据位置 |
| --- | --- | --- | --- | --- | --- |
| 最初 | **经典黎曼猜想** \(\mathsf B_{\mathbf 1}\)。全秩大黎曼猜想在 \(\mathbb Q\) 上的秩一平凡特例，要求实际 \(\zeta\) 的每个非平凡零点 \(\rho\) 均满足 \(\Re\rho=\tfrac12\)。 | \(\mathsf E_\zeta\) 要求每个 \(p\in\mathbb R[t]\) 满足 \(0\le\mathcal L(tp^2)\le(4/9)\mathcal L(p^2)\)。给定全秩矩见证 \(\Pi\)，取平凡特征与零虚平移，将 \(\Pi(1,\mathbf1)\) 的两条不等式同除以 \(2\)，即得 \(\pi_\zeta:\mathsf E_\zeta\)。[母体命题](parts/targets.texinc#L146) · [全秩见证的限制](parts/grand_riemann.texinc#L231) | 在该分量，\(L(s,\mathbf1)=\zeta(s)\)，自对偶乘积为 \(\xi^2\)，故 \(\mathcal L_{\mathbf1}=2\mathcal L\)。正文给出算术系数极限的实现。Lean 在同一输入上核验全部 Taylor 系数和每个实多项式的倍数关系。[矩恒等式](lean/GAlgebra/TrivialFiber.lean#L418) · [秩一特例](parts/grand_riemann.texinc#L231) | \(\mathsf E_\zeta\Longleftrightarrow\mathsf B_{\mathbf 1}\)。正向回读 \(D_\zeta(\pi_\zeta):\mathsf B_{\mathbf 1}\) 证毕经典命题。[回读定理](parts/spectral_moments.texinc#L155) | [`thm:grh-family-readback`](proof-index.md#proof-thm-grh-family-readback) · [`thm:xi-moment-readback`](proof-index.md#proof-thm-xi-moment-readback) |
| 最初 | **带光滑紧支外力的 Navier–Stokes 有限时间爆破**。每个 \(\nu>0\)，全空间上零初值、\(0\le t<1\) 光滑、动能有界且 \(\limsup_{t\uparrow1}\lVert u(t)\rVert_\infty=\infty\)，外力在 \(\mathbb R^3\times(0,\infty)\) 光滑紧支。 | \(\mathsf E_{\rm per}\)。单位黏性下存在合法的 \((a,R,v)\)，满足 \(F_{a,R}(v)=0\) 及 \(v\not\equiv0\)。[母体存在性](parts/targets.texinc#L168) | 整周期有序复合在所列条件下给出尾方程闭合，并保留接缝、远场迹及已核验的有限读数。[整周期闭合](parts/flow_periodic.texinc#L216) · [有限读数](parts/flow_periodic.texinc#L4619) | \(\mathsf E_{\rm per}\Longrightarrow\mathsf P_{\rm NS}\)。控制右逆及紧支脉冲给出回读，黏性伸缩覆盖每个 \(\nu>0\)。[周期回读](parts/flow_periodic.texinc)（`lem:flow-period-controlled-inverse`、`thm:flow-period-pulse-readback`） | [`lem:flow-period-controlled-inverse`](proof-index.md#proof-lem-flow-period-controlled-inverse) · [`thm:flow-period-pulse-readback`](proof-index.md#proof-thm-flow-period-pulse-readback) |
| 追加 | **二元哥德巴赫猜想**。每个偶数 \(N\ge4\) 为两个素数之和。 | 对每个偶数 \(N\ge4\)，\(G_2(N)>0\)。[和频条件](parts/prime_poisson.texinc#L66) | 去阻尼后的和频 \(G_2(N)\) 精确读取加权素数对。[整数关系投影](parts/prime_poisson.texinc#L4) 每个充分大的二倍尺度已有正比例的偶数具有足量素数分拆。[正比例见证](parts/research_arithmetic.texinc#L25) | 各 \(N\) 的 \(G_2(N)>0\) 与该 \(N\) 有素数分拆等价。[计数回读](parts/prime_poisson.texinc)（`prop:prime-additive-readback`） | [`prop:prime-additive-readback`](proof-index.md#proof-prop-prime-additive-readback) |
| 追加 | **孪生素数猜想**。对每个阈值 \(X\) 存在 \(p>X\)，且 \(p,p+2\) 均为素数。 | \(T_{(0,2)}(t)\to\infty\)（\(t\downarrow0\)）。[差频条件](parts/prime_poisson.texinc#L67) | 差频 \(2\) 的 Abel 迹给出孪生素数对的非负加权和。[差分投影](parts/prime_poisson.texinc#L55) | \(T_{(0,2)}(t)\to\infty\)（\(t\downarrow0\)）与素数对首项无界等价。[计数回读](parts/prime_poisson.texinc)（`prop:prime-additive-readback`） | [`prop:prime-additive-readback`](proof-index.md#proof-prop-prime-additive-readback) |
| 追加 | **Hardy–Littlewood 素数 \(k\) 元组猜想**。每个 \(k\ge1\) 及每个固定、互异、可容许且以 \(0\) 为首项的偏移组。 | 每个可容许偏移组的加权计数 \(R_{\mathbf h}(X)\sim\mathfrak S(\mathbf h)X\)。[渐近条件](parts/prime_poisson.texinc#L73) | 关系投影精确给出 \(R_{\mathbf h}(X)\)，可容许组的奇异级数 \(\mathfrak S(\mathbf h)\) 为正。[加权计数](parts/prime_poisson.texinc#L55) | 每组的 \(R_{\mathbf h}(X)\sim\mathfrak S(\mathbf h)X\) 与普通计数 \(\pi_{\mathbf h}(X)\sim\mathfrak S(\mathbf h)X/(\log X)^k\) 等价。[加权渐近回读](parts/prime_poisson.texinc)（`prop:prime-additive-readback`） | [`prop:prime-additive-readback`](proof-index.md#proof-prop-prime-additive-readback) |
| 追加 | **勒让德猜想**。每个整数 \(m\ge1\) 的 \((m^2,(m+1)^2)\) 含有素数。 | 对每个 \(m\ge1\)，\(I(m)>0\)。[区间条件](parts/prime_poisson.texinc#L80) | 同一素数场的去阻尼系数在平方区间求和，精确给出 \(I(m)\)。[区间读数](parts/prime_poisson.texinc#L55) 每个充分大的二倍尺度已有正比例的平方区间含有足量素数。[平方窗见证](parts/research_arithmetic.texinc#L25) | 各 \(I(m)>0\) 与对应开区间含有素数等价。[区间回读](parts/prime_poisson.texinc)（`prop:prime-additive-readback`） | [`prop:prime-additive-readback`](proof-index.md#proof-prop-prime-additive-readback) |
| 全秩子义务 | **原始 Dirichlet 特征的广义黎曼猜想**。每个实际原始特征的全部非平凡零点。 | 每个实际原始 Dirichlet 纤维满足全称局部化矩条件 \(\mathsf E_\pi\)。[矩条件](parts/grand_riemann.texinc#L194) | Fourier–Mellin、对偶平方谱与虚平移给出秩一解析输入。[秩一输入构造](parts/grand_riemann.texinc#L45) | 逐纤维全称局部化矩正性与该特征的临界线命题等价。[自守矩回读](parts/grand_riemann.texinc)（`thm:grh-localized-moments`） | [`thm:dirichlet-analytic-input`](proof-index.md#proof-thm-dirichlet-analytic-input) · [`thm:grh-localized-moments`](proof-index.md#proof-thm-grh-localized-moments) |
| 追加 | **有理数域上的全秩大黎曼猜想**。每个 \(n\ge1\) 和每个单位归一化尖点自守 \(\pi\) 的标准 \(L(s,\pi)\) 的全部非平凡零点。 | 在给定解析输入的秩域内，每个 \(\pi\) 满足全称局部化矩条件 \(\mathsf E_\pi\)。[全秩判据](parts/grand_riemann.texinc#L231) | 对偶平方谱保留原零点与中心重数。在所列解析输入及矩条件下给出算子完成。秩一平凡纤维的对偶乘积为 \(\xi^2\)，故 \(R_{\mathbf1}=2R\)、\(\mathcal L_{\mathbf1}=2\mathcal L\)。[平凡分量回读](lean/GAlgebra/TrivialFiber.lean#L429) · [平方谱](parts/grand_riemann.texinc#L145) · [算子完成](parts/grand_riemann.texinc#L194) | 全族矩条件与全秩零点命题等价。全秩结论限制到平凡特征和零虚平移，即得经典黎曼猜想。[矩回读与经典特例](parts/grand_riemann.texinc#L231) | [`thm:grh-localized-moments`](proof-index.md#proof-thm-grh-localized-moments) · [`thm:grh-family-readback`](proof-index.md#proof-thm-grh-family-readback) |
| 联合极限子义务 | **硬球多体相流 → BBGKY**。固定合法粒子参数和可积入射接触迹，取 \(j\le k\le N\)。 | 同一对称制备下合法多体密度的边缘信息及可积入射接触迹。 | 已证边缘化的积分复合、接触面通量及弹性碰撞不变量，覆盖所列固定参数和接触迹条件。 | 保留所列接触迹条件，固定 \(N\) 与活动度归一分别读取系数 \((N-k)a^2\) 与 \(\lambda a^2\)。[通量回读](parts/kinetic_limit.texinc#L213) | [`prop:kinetic-contact-flux`](proof-index.md#proof-prop-kinetic-contact-flux) |
| 联合极限子义务 | **BBGKY → 硬球玻尔兹曼**。同一制备和粒子时间窗 \(s\le T/\delta\) 上的碰撞与速度矩。 | 固定 \(\delta\) 时，初值、输运测试及入射接触配对按所列弱式收敛。配对极限为同地乘积。[弱式条件](parts/kinetic_limit.texinc#L251) | 对给定可积入射接触迹已证固定参数的时间弱式及碰撞不变量。[接触通量](parts/kinetic_limit.texinc#L213) | 给定收敛读取 \(Q(f,f)\) 的弱式。中心化尾界下，给定共同窗的 \(D_{\rm BG}=o(\delta)\) 可参与归一化矩的联合读回。[误差合成](parts/kinetic_limit.texinc#L366)（`thm:kinetic-joint-budget`） | [`prop:kinetic-contact-flux`](proof-index.md#proof-prop-kinetic-contact-flux) · [`thm:kinetic-joint-budget`](proof-index.md#proof-thm-kinetic-joint-budget) |
| 联合极限子义务 | **玻尔兹曼 → 不可压缩 Navier–Stokes–Fourier**。近 Maxwell 制备的共同光滑窗。 | 在碰撞与速度矩测试下具所列二阶展开，且线性化碰撞算子在所用域上具有单射性及两个输运源的逆证书。[矩闭合条件](parts/kinetic_limit.texinc#L308) | 在同一碰撞归一中给出碰撞二次型、守恒量及应力和热通量的配对恒等式。[闭合推导](parts/kinetic_limit.texinc#L308) | 在同一窗口调用所列展开和碰撞逆。中心化尾界下，给定 \(D_{\rm kin}=o(\delta)\) 可参与联合读回。[矩与误差回读](parts/kinetic_limit.texinc#L366)（`thm:kinetic-joint-budget`） | [`prop:kinetic-nsf-moment-closure`](proof-index.md#proof-prop-kinetic-nsf-moment-closure) · [`thm:kinetic-joint-budget`](proof-index.md#proof-thm-kinetic-joint-budget) |
| 追加 | **硬球 → 不可压缩 Navier–Stokes–Fourier 幂律联合极限**。固定近 Maxwell 制备与共同光滑窗，要求存在与 \(a\) 无关的 \(0<\beta<1,\kappa>0\)，使 \(\delta=a^\beta,\ R_a=a^{-\kappa},\ \mathbb E[N]a^2\sim\delta^{-1}\)，同时归一化矩在 \(L^\infty([0,T];L_x^1)\) 收敛。 | 中心化尾界下的充分条件为共同时间窗上 \(D_{\rm BG}+D_{\rm kin}=o(\delta)\)，指数及截断范围见定理。[联合误差条件](parts/kinetic_limit.texinc#L366) | 已证活动度制备、总比较复形和一粒子中心化尾界。全局 Maxwell 平衡子域给出实际联合极限的证明，覆盖 \(0<\beta<1/2\) 及任意固定 \(T,\kappa>0\)。[平衡子域的证明](parts/kinetic_limit.texinc#L438) 空间非均匀、宏观零场且相对 Maxwell 的一致扰动为 $o(\delta)$ 的合法制备也已取得相同的尖锐幂指数范围。[非平衡证明](parts/research_dynamics.texinc#L148) | 给定共同误差条件回读密度与速度。对平衡及所列宏观零场的合法制备，在原题 \(0<\beta<1\) 内，任意固定 \(T,\kappa>0\) 时，原联合极限恰在 \(\beta<1/2\) 成立。[误差门禁与平衡子情形](parts/kinetic_limit.texinc#L366)（`thm:kinetic-joint-budget`、`prop:kinetic-equilibrium-joint`） | [`thm:kinetic-joint-budget`](proof-index.md#proof-thm-kinetic-joint-budget) · [`prop:kinetic-equilibrium-joint`](proof-index.md#proof-prop-kinetic-equilibrium-joint) · [`thm:research-kinetic-entropy`](proof-index.md#proof-thm-research-kinetic-entropy) |
| 追加 | **三维环面硬球玻尔兹曼大数据经典适定性**。每个光滑非负、速度快速衰减且质量、能量有限的初值。 | 同一解类中的局部经典解、合法重启、局部唯一性、统一正重启寿命及有限端点的延拓范数界。 | 在这些条件下，重合区间的唯一性给出最大解拼接，正寿命下界及范数界给出端点延拓。 | 保留所列局部与有限端点前提，得到原解类的全局存在、非负性及唯一性。[条件延拓回读](parts/kinetic_limit.texinc#L596) | [正文延拓论证](parts/kinetic_limit.texinc#L596) |
| 追加 | **三维周期无外力 Navier–Stokes 全局光滑性**。任意 \(\nu>0\) 及光滑周期无散度初值。 | 同一初值解类中的局部经典解、合法重启、局部唯一性及有限端点的延拓范数界，重启寿命有统一正下界。 | 已证通量读数保持带符号的相互作用。在所列延拓条件下，局部解可沿相同压力规范拼接。[带符号通量](parts/kinetic_limit.texinc#L467) 沿一个坐标平移不变的全部光滑三分量初值已取得全时间解。[全局解](parts/research_dynamics.texinc#L130) | 在所列局部与有限端点前提下回读全局光滑速度与空间均值零的压力。[条件延拓回读](parts/kinetic_limit.texinc#L596) | [正文延拓论证](parts/kinetic_limit.texinc#L596) |

<a id="经典母命题-pnp-的证明义务"></a><a id="经-3-sat-归约的二型-g-pde-证明过程"></a>

## PNP 的目标与归约

`GAlgebra.Complexity.PEqualsNP` 定义为 `InP = InNP`。`p_subset_np` 接收 `InP L` 并返回 `InNP L`。`equality_iff_np_subset_p` 的右端为 `∀ L, InNP L → InP L`。3-SAT 的全域见证要求同一台确定性机器在每个合法输入上正确判定，时间由原始位长的同一多项式控制。[PNP](proof-index.md#pnp) · [两个定理](proof-index.md#proof-prop-p-equals-np-inclusion)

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

## 复核

以下 `lake` 命令在本包目录执行。要重放上面的秩一例子，将代码块另存为 `.lean` 文件，在完成构建后执行 `lake env lean 文件路径`。全库 `Audit.lean` 按映射调用每个声明的 `#check` 与 `#print axioms`。[审计入口](lean/Audit.lean) · [逐条输出](../LEAN_BUILD_EVIDENCE.txt#L184)

从仓库根目录运行 `python -B audit/check_mapping.py` 可核对 45 个对象及全部 TeX–Lean 映射。印刷编号取自正式稿编译产生的 `.aux`，传入 `--tex-aux 路径` 可核对。传入 `--lean-output 路径` 可将独立运行 `lake env lean lean/Audit.lean` 所得的 UTF-8 标准输出与逐条归档比对。`--write` 同步 JSON 定位、索引、分类表、TeX 附录和 Lean 审计入口。[映射生成与核对](../audit/check_mapping.py)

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
