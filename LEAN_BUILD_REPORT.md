# GAlgebraPlus 纯 Lean 构建与核验报告

核验日期为 **2026-12-03（北京时间）**。在提交 `b0be6c9` 的工作树上，以 Lean 4.36.0 从独立副本清洁构建并重放内核。正式稿共 280 页。归档 164 项输入，独立副本的 104 项 Lean 源码及构建输入和 10 份实例与工作树逐字节相同。[完整输入清单](LEAN_BUILD_EVIDENCE.txt#L5219)

## 编译摘要

| 检查 | 实测结果 |
| --- | --- |
| 清洁构建 | 225 个 Lake 作业，164.991 秒，编译警告 0 条。[核验输出](LEAN_BUILD_EVIDENCE.txt#L19) |
| 内核重放 | 已分别重放数学库 `GAlgebra`、统一入口 `GAlgebraPlus` 和审计入口 `Audit`，并逐个重放命令行的三个支持模块。[核验输出](LEAN_BUILD_EVIDENCE.txt#L147) |
| 声明与公理 | 1009 个不同声明逐一执行 `#check` 及 `#print axioms`。[核验输出](LEAN_BUILD_EVIDENCE.txt#L156) |
| 内蕴事件回读 | 从三个四态漂移模型取得有符号回执，缺协议或缺叶时拒绝，空回执伪造通过的证明被内核拒绝。[核验输出](LEAN_BUILD_EVIDENCE.txt#L5051) |
| 物理五项 | 五份实际回执与其坐标均已回放，独立核验五个对照断言的否定并逐一拒绝相反断言。严格 C 的零相干对照与缺叶、缺协议的拒绝已核验。[核验输出](LEAN_BUILD_EVIDENCE.txt#L5069) |
| 逻辑、生命、信息与治理十三项 | 内核重放 15 份有符号事件回执，逐一证实对照命题的否定并拒绝反向断言。另验证缺少协议、缺少原子和不可行状态。第 43 项占三个事件键。[核验输出](LEAN_BUILD_EVIDENCE.txt#L5192) |
| 证书回放 | 八份固定原输入的裁决及完整 SHA-256 标识逐一相符，另核验父证书、未见区间、外部提议、零预算和篡改拒绝。[核验输出](LEAN_BUILD_EVIDENCE.txt#L4956) |
| 导出的 Lean 证明 | 九份文件各自从原输入重建图册，内核核验 `taskAccepts`、`taskHit` 和 `EndpointSpec`。将权 56 改为 55 后内核拒绝。[九份证明](LEAN_BUILD_EVIDENCE.txt#L4977) · [负对照](LEAN_BUILD_EVIDENCE.txt#L4997) |
| $P=NP$ 证明过程中的 3-SAT 二型回读 | 对照 768 个小公式的真值表、512 个容量图的独立匹配答案。另核验容量不足、影点奇偶环、归约像与超预算判定位。对 2048 次蕴含输入与 640 次一般输入的方程点值查询，分别与固定坐标的独立最小距离对照，另验剩余域内路径两端和奇环。三阶表测试覆盖 128 个四变量公式、33,280 个更新表项，以及归约两端进入剩余域的四组原始输入。仿射拼接另与 256 对子空间的独立交空间、768 个原始小公式和 128 个五变量混合系统的真值对照，复验四组棱柱的奇偶电荷和稠密子句的预算耗尽。新的函数位消去与 Horn 分支对照 768 个公式的真值和独立取向，另核验 278 张运算表、1024 组扩展位赋值、稠密公式两端及四组未决域归约。[核验输出](LEAN_BUILD_EVIDENCE.txt#L5385) |
| 来源与映射 | 6 项 G 框架公开引文，328 项 TeX–Lean 映射涵盖基础谱 44 项和另列的 $P=NP$ 母命题。数学源码中有 997 个公开定理。三份汇编与设计输入逐一核对摘要和实际定位。[核验输出](LEAN_BUILD_EVIDENCE.txt#L5212) |
| 文档与来源定位 | 首页和索引直接定位每个母题。核对现行 Markdown 的相对链接、片段、行号和研究文章格式。[核验输出](LEAN_BUILD_EVIDENCE.txt#L6603) |
| 原十四项结果 | 7 项双向等价、6 项充分回读、1 项精确读数。[核验输出](LEAN_BUILD_EVIDENCE.txt#L6596) |

## 证明覆盖范围

**法空间内蕴回读不构成经典原题的附加条件。** 在原题假设内证得覆盖完整量词的母体见证，再施用同一输入上的已证正向回读，即证毕经典原题。定理 11.7 将原始类型化任务的可判定验收与同一合法图册中的行等式、列权符号和标量门禁逐项对照。[验收标准](GAlgebraPlus/README.md#验收标准) · [正式稿](GAlgebraPlus/parts/plus_engine.texinc) · [Lean 对照定理](GAlgebraPlus/lean/GAlgebra/PlusTheory.lean)

有理原子输入可在零轮搜索中认证两种局部化平方和对任意有理值测试非负。秩一第零截断的上侧余量为 $-11/135$，该截断对任意权向量都无法通过。全秩黎曼的矩判据已证。该路线内部待证的是每个合法秩、每个实际自守纤维对所有实多项式的矩不等式。高斯极向算例在 $1\le X\le2$ 上的整段下界为 56，对应 Bernstein 权 $(56,80,96)$。实际周期中心的投影、逆界和共同窗随任务登记。[全秩回读](GAlgebraPlus/proof-index.md#proof-thm-grh-family-readback) · [任务与适用域](GAlgebraPlus/README.md#纯-lean-求解与理论对照) · [十四项登记](GAlgebraPlus/README.md#原十四项证明义务进度表)

继承的秩一声明、有限算术抽样另行运行。高度 192 的有限窗口抽样得到 `some (74, 84)`，变号检查得到 `some [true]`。[核验输出](LEAN_BUILD_EVIDENCE.txt#L4948)

八族 44 个母题均已按各自的题面、前提及见证验收。第 8、26 项与原十四项直接对应，按唯一编号净增 42 个母题。原十四项的 7 个双向等价、6 个充分回读和 1 个精确读数按具体原命题的量词登记。其中硬球联合极限已覆盖 Maxwell 平衡及所列宏观零场、相对扰动一致为 $o(\delta)$ 的合法非平衡制备。[八族逐项记录](GAlgebraPlus/proof-index.md#八族逐项验收) · [非平衡子域](GAlgebraPlus/proof-index.md#proof-thm-research-kinetic-entropy)

33 个母题有 35 条事件登记，分别为 18 个 A、5 个 B、8 个 AB、4 个 C。三个漂移模型、五个物理模型与其余十五个模型合计产生 23 份完整回执，覆盖 21 个母题。第 43 项占三个事件键。其余 12 条登记依赖所列协议、来源及有符号的原子观测。[分族统计](GAlgebraPlus/proof-index.md#各族的事件与有限模型) · [第 43 项](GAlgebraPlus/proof-index.md#event-43)

1009 个受审声明包括定理、定义和结构。映射表注明内核负责的步骤、正文的数学论证和经典输入。连续统假设条目由已给的两端模型回读不可证性，整数多项式条目调用丢番图表示定理。Yang–Mills 的谱隙判据已在识别出的理论和逐测试收敛下证成。四维原题待证的是对每个紧单规范群 $G$，存在符合公理的非平凡四维连续理论，且该理论有正谱隙 $m_G>0$。[连续统假设](GAlgebraPlus/proof-index.md#fos-01) · [丢番图判定](GAlgebraPlus/proof-index.md#fos-10) · [Yang–Mills](GAlgebraPlus/proof-index.md#fos-25)

项目另列的经典母命题 $P=NP$ 目前待证。以下 3-SAT 推导与 G-PDE 构造均为这项母命题的中间结果。[母命题与验收](GAlgebraPlus/proof-index.md#pnp)

3-SAT 的容量回执在原输入上核验。对每个固定预算指数，当前候选的误判语言为 NP-完全，任意 3-CNF 都能以多项式位成本归约到其超预算域。Lean 核验归约的元数与可满足性双向回读，正式稿证明进入该域和费用上界。全域统一多项式见证仍待证。[数学证明](GAlgebraPlus/parts/sat_readback.texinc) · [Lean 归约](GAlgebraPlus/lean/GAlgebra/SatLift.lean)

G-PDE 的初值由原公式在给定赋值上的真值确定。Lean 核验差分方程的唯一解、精确阈值和终端回读。正式稿证明整个剩余域的统一多项式点值求解与 $P=NP$ 等价，给出蕴含子域的整数割解以及同号边覆盖下的位界。奇环使该实现产生指数多个分支，全域多项式见证仍待证。[唯一解与位成本](GAlgebraPlus/parts/sat_eikonal.texinc) · [纯 Lean 点值算法](GAlgebraPlus/lean/GAlgebra/SatEikonalCut.lean)

三阶表给出模型完备性和单步更新恒等式。在任意合法原始 3-CNF 上，Lean 将一次单位更新的指定格与原始可满足位双向对应。四个模型在各坐标上取得三票相同值时服从该值，平票按给定位取值。若这个运算保持模型，四个三位投影的读数就足以计算四位查询。正式稿给出多项式取向判定和不受这种运算保持的归约实例。当前登记为 1 项待证母命题、63 条所属推导。[原命题](GAlgebraPlus/proof-index.md#pnp) · [单格回读](GAlgebraPlus/lean/GAlgebra/SatGuard.lean#L377) · [四面合成](GAlgebraPlus/lean/GAlgebra/SatPatch.lean#L26)

在同一母命题的指定格上，Lean 已证从实际输入恢复源子句、仿射投影的四位奇偶判据，以及两侧子句在共同线性读数上的拼接。正式稿证明完整程序的位成本和三部子句族在任意顺序下的显式表下界。[求值定理](GAlgebraPlus/proof-index.md#proof-thm-pnp-affine-join) · [表示下界](GAlgebraPlus/proof-index.md#proof-prop-pnp-join-width)

Lean 对任意有限元数证明，六个与或输出使保持模型的一致运算在四个开关上共用同一输入投影。新程序从实际子句识别函数位并回算，在可翻转为 Horn 的核心上求最小模型，已核验每个实际返回的肯否答案。正式稿还证明任意 3-SAT 输入都可送至合成程序的未决域。[模型修复及回读](GAlgebraPlus/proof-index.md#proof-thm-pnp-wire-repair) · [全源归约](GAlgebraPlus/proof-index.md#proof-thm-pnp-wire-residual)

固定机器的每份肯定输出均在原变量上重新验证。Lean 核验预算方程的唯一解、成功描述的联合费用判据及加权码的复原。正式稿以三点变换的有限平均证明全部可满足三文字公式的编码界，并给出直接编码达到线性主项的公式族。该族另有同一个一步程序。原命题所需的全输入统一多项式界待证。[固定程序](GAlgebraPlus/proof-index.md#proof-thm-pnp-witness-clock) · [加权码](GAlgebraPlus/proof-index.md#proof-thm-pnp-model-code) · [长度下界](GAlgebraPlus/proof-index.md#proof-prop-pnp-witness-limit)

汉明球求解器对任意有限公式的肯定输出和完备性已由 Lean 核验。对不超过三文字的子句，正文核算覆盖表和球内搜索的全域位成本。正交方向表对每个赋值都有超过半数的一致位。复制后的严格优势可读回可行位。最少违反子句的规则在一族由任意源公式构造的输入上选错第一位。统一多项式时间选择仍待证。[汉明球时间界](GAlgebraPlus/proof-index.md#proof-thm-pnp-hamming-cover) · [正交选择](GAlgebraPlus/proof-index.md#proof-thm-pnp-direction-choice) · [误判域](GAlgebraPlus/proof-index.md#proof-prop-pnp-direction-score)

原赋值计数现已覆盖任意有限三文字公式和原名钉位。Lean 核验仿射投影、精确消元计数、截断和边界、任意源公式的三元支撑归约和奇偶环的双向判读。正文给出位时间、独占列与首个不同矩的精确值。另将钉位计数与 768 个原式的直接真值作对照，按原子句核验长度三与四的环首次出现矩差的阶数，并检查长度三至七的全部 248 个电荷串。这些是同一 PNP 母命题下的已证步骤。[计数定理](GAlgebraPlus/proof-index.md#proof-thm-pnp-affine-face-count) · [奇偶环](GAlgebraPlus/proof-index.md#proof-thm-pnp-cycle-moments)

窗口求解器从实际原子句取全局仿射投影，逐轮登记奇偶方程。局部约束的写回、精确计数的坐标分拆和上一计数器的全输入一致性均已通过内核。实例包括重命名的含弦图、非连通图、七十个名字中只观察六个位的计数，以及 139 条 Steiner 子句的有限反证。独立程序穷尽这 31 个名字的 736281 个六变量窗口，逐一验证其非空行子集都至少多出两个邻接变量。固定宽度未决域的任意源归约及完整程序的节点下界见正文。[三条所属推导](GAlgebraPlus/proof-index.md#proof-thm-pnp-window-hull) · [源公式归约与有限反证](GAlgebraPlus/lean/GAlgebra/SatWindowObstruction.lean)

全局校验程序从原子句生成两位一组的仿射读数。Lean 核验严格正性对原式的两向回读、解的唯一性、傅里叶归一化和四点评价修复。独立真值对照覆盖 83 个小公式和 384 个校验系统，并复核 40 个相交平面的唯一缺点。23 顶点端口的两个相反实例各留下 294 条校验，31 变量的两份实际三元原式各留下 386 条。一般合并程序的位成本、实际原式的叶数和高圈长归约由正文证明。[全域解](GAlgebraPlus/proof-index.md#proof-thm-pnp-syndrome-spectrum) · [源公式与剩余难度](GAlgebraPlus/parts/sat_syndrome.texinc)

奇偶匹配的双向回读、原自旋能量与违反子句数的等式，以及同时合并互补门的逐赋值保真均经内核核验。原生匹配程序与独立枚举在不超过六个顶点的全部 33,868 个简单图上相符。两份各含 112 个三文字子句、311 条独立校验的原输入经父公式匹配分别得到肯定与否定。一般图实现、曲面求值及其位成本由正文证明。[程序实测](LEAN_BUILD_EVIDENCE.txt#L5385) · [匹配与自旋能量](GAlgebraPlus/parts/sat_parity_frame.texinc) · [原始子句回读](GAlgebraPlus/lean/GAlgebra/SatParitySpin.lean)

独立计算从原公式重建分裂图的割空间，并在 110 份含短行、空行、环或重边的输入上比较整个带符号自旋多项式。596 份固定原赋值的最小能量均符合违反数等式，1,472 个整数插值点的偶子图求和均与直接自旋求和相等。[独立计算与原始输出](LEAN_BUILD_EVIDENCE.txt#L5658) · [自旋多项式和适用域](GAlgebraPlus/proof-index.md#proof-thm-pnp-parity-spin)

带权原子句的零损失、辅助位的最小值、剩余网络的闭集投影与部分赋值延拓均有独立的 Lean 声明。对三个名字上的全部 256 种子句族，程序的翻转识别、最小值和全部原模型均逐一与直接枚举相符。160 个有向网络逐割核对了最大流及全部最优割。[原生对照](LEAN_BUILD_EVIDENCE.txt#L5385) · [可见模型回读](GAlgebraPlus/lean/GAlgebra/SatCutProjection.lean) · [最小割与判定位](GAlgebraPlus/proof-index.md#proof-thm-pnp-cut-energy)

任意合法原式到平衡三元公式的可满足性已由 Lean 双向核验。两份各有 1,224 行、465 个名字的输入均实际通过剥离与写回复核。该类否定输入需要试验 $2^n$ 个奇偶向量的计数由正文证明，其中 $n$ 为变量数。[归约与模板](GAlgebraPlus/lean/GAlgebra/SatCutObstruction.lean) · [独立秩计算与原始输出](LEAN_BUILD_EVIDENCE.txt#L5776) · [规范自由位的维数](GAlgebraPlus/proof-index.md#proof-thm-pnp-cut-residual)

边界表在 768 份原式、1,024 个五点图及二端口的全部可见赋值上核对。对相同的 768 份原式，给定名字范围内的最大支集逐一与独立三态枚举对照。两份 1,255 行的双连通原式均由预算内程序取得判定位。每份非空修复必须覆盖整链的结论另经 Lean 双向核验，72 个物理位的正反两例均原样到达剩余域。[原生正反对照](LEAN_BUILD_EVIDENCE.txt#L5385) · [最大支集与程序](GAlgebraPlus/lean/GAlgebra/SatScopedFixing.lean) · [全支集归约](GAlgebraPlus/proof-index.md#proof-thm-pnp-fixing-support)

二文字代换的模型回读与 768 份原式的全部赋值逐一核对。共同平移的高斯基也与同批原式所有翻转逐一核对。私有变量消元及平移截面在 448 与 3,584 行的实际三文字公式上恢复两端，418 行的正反原式则完整保留 124 个名字。独立实现另核对七个固定源模型下的 2,156,784 份双位查询，并在两份 62,272 行输入上逐行恢复源式。[原生正反对照](LEAN_BUILD_EVIDENCE.txt#L5385) · [原式双位查询与稀疏大例](LEAN_BUILD_EVIDENCE.txt#L5927) · [联合求解器](GAlgebraPlus/lean/GAlgebra/SatTranslationQuotient.lean) · [零平移剩余域](GAlgebraPlus/proof-index.md#proof-thm-pnp-rigid-parity)

独立代表程序从四份各有 418 行的带符号原式恢复出各自的 139 行源式。另在 1,212 份线性实例上核对全部 48,832 个子族的亏数，在 1,000 份多末端小图上核对全部可达点。Lean 核验误删外部取值、联合读数及超限转交的对照。另在 640 份仿射原式上逐例核对满秩核的模型数与乘积表秩。[原生对照](LEAN_BUILD_EVIDENCE.txt#L5385) · [全部子族与联合回代对照](LEAN_BUILD_EVIDENCE.txt#L6158) · [有限域回代](GAlgebraPlus/lean/GAlgebra/SatBooleanPullback.lean)

## 文档审计

索引把定理中的直接文献链接列在对应证明行，并保留前言和附录中的独立引用。Hodge 条目标明次数界对固定簇、嵌入和余维的全部类共用。Wigner 条目标明两次采样判据的共同递推前提。历史文章将 11 月 28 日的 51 项输入定位到当日归档。[定理与核验范围](GAlgebraPlus/proof-index.md#定理构造与核验范围) · [Hodge](GAlgebraPlus/proof-index.md#fos-24) · [两次采样判据](GAlgebraPlus/proof-index.md#fos-39)

全仓证据链审计逐题列出已得见证与原问范围，文档复核同时比对八族归属、验收类型及每题的主定理、补充定理和事件链接。[全仓证据链审计](src/markdown/1795704572379_GAlgebraPlus%20所有证明义务的证据链审计.md#3-八个研究族的四十四项母题)

逐份文档和复核脚本的摘要以 `DOC` 开头，随原始证据归档。在仓库根目录运行 `python -B audit/check_documentation.py --check-archive` 可复验这些输入。[核验输出](LEAN_BUILD_EVIDENCE.txt#L6603)

## 公理依赖

同一声明只计一次。表中列出独立审计给出的完整传递集合。

| 传递公理集合 | 声明数 |
| --- | ---: |
| 空集 | 179 |
| `Classical.choice` | 1 |
| `Quot.sound` | 9 |
| `propext` | 98 |
| `Classical.choice`、`Quot.sound` | 2 |
| `Quot.sound`、`propext` | 192 |
| `Classical.choice`、`Quot.sound`、`propext` | 528 |
| **合计** | **1009** |

11 月 28 日的原始核验日志按原字节保存，历史研究文章的行号指向当日记录。[上次构建报告](audit/baselines/2026-11-28/LEAN_BUILD_REPORT.md) · [当日日志](audit/baselines/2026-11-28/LEAN_BUILD_EVIDENCE.txt)

本报告适用仓库级维护文档的 Apache License 2.0 许可。[许可范围](README.md#许可)
