# GAlgebraPlus 纯 Lean 构建与核验报告

## 2026-12-12 公开仓正文与证据字段复核

本次以公开仓工作树为输入。45 项研究对象的映射分列给定前提、Lean 定理、TeX 标签、开放数学义务、交叉验证与运行记录。第 20 项的 `coercive_step` 可按声明参数与返回类型检查；Hilbert 空间的唯一解和闭约束下的同时有限检验分别定位到正文定理。[字段与示例](GAlgebraPlus/README.md#前提与证据字段)

独立目录的 128 份 Lean 源文件、工具链声明与 Lake 配置已和工作树逐字节比对。在该目录复用构建缓存执行 `lake build`，重放 `lean/Audit.lean`，并运行 `leanchecker GAlgebra`、`leanchecker GAlgebraPlus` 与 `leanchecker Audit`。1,371 个声明的类型与公理输出同归档逐行一致。正式稿经三轮编译为 384 页，469 条映射的定理编号已对照本次编译的标签核验。[声明索引](GAlgebraPlus/proof-index.md#研究对象证据索引) · [当前输入与 PDF 指纹](audit/evidence-index.sha256)

在公开仓根目录分别运行 `python -B audit/check_obligations.py` 与 `python -B audit/check_obligations.py --evidence LEAN_BUILD_EVIDENCE.txt`，均使用当前清单核验同一历史内核输出，生成的 JSON 回执逐字节一致。指定其他证据文件时，按该文件所附清单核对。

## 2026-12-11 公开仓证据索引复核

本次从公开仓提交 `5ffcc53`（`v4.1.0-2-g5ffcc53`）的工作树取材。在独立目录复制该仓的 Lean 源码、Lake 配置和工具链声明，以 Lean 4.36.0 运行 `lake build`（281 个作业），并分别运行 `lake env leanchecker GAlgebra`、`lake env leanchecker GAlgebraPlus` 和 `lake env leanchecker Audit`。四条命令均返回 0。重新运行 `lean/Audit.lean` 后，1,371 个声明的类型与公理输出同 12 月 5 日归档逐行一致。第 8 项的两条 `#check`、两条 `#print` 和两条 `#print axioms` 亦在该副本重放。[秩一回读命令](GAlgebraPlus/README.md#秩一回读) · [类型及公理归档](LEAN_BUILD_EVIDENCE.txt#L184)

12 月 11 日编译的正式稿共 385 页。索引以最终 LaTeX 标签定位 469 条映射，按八族编号与 PNP 汇集为 45 项研究对象。第 8 项的秩一回读见正式稿定理 7.40，PNP 的定义见正式稿定义 16.9。[对象索引](GAlgebraPlus/proof-index.md#研究对象证据索引) · [正式稿](GAlgebraPlus_lawspace_proofs.pdf) · [本版输入与 PDF 指纹](audit/evidence-index.sha256)

## 2026-12-05 独立构建归档

核验日期为 **2026-12-05（北京时间）**。在提交 `eaa55b5` 的工作树上，以 Lean 4.36.0 从独立副本清洁构建并重放内核。正式稿共 383 页。归档 277 项输入，独立副本的 132 项 Lean 源码及构建输入和 18 份实例与工作树逐字节相同。[完整输入清单](LEAN_BUILD_EVIDENCE.txt#L6857)

本轮按可用的原观测和成本核验 G-PDE 求解能力。Poisson 边值问题给出源项范数的紧误差界。可数构形上的正线性输运给出稳定而全域不可计算的长期读数。有限仿射场的终值歧义及最少联合观测数可由原行计算，逐个原始探针的查询预算另有紧界。七项一般定理不占用 PNP 推导编号。[独立复核与原始输入](LEAN_BUILD_EVIDENCE.txt#L31732)

同一带噪报告的整场估计可以在任意显式有限源库上同时交回原空间估计、权重与平方误差界。全体报告的最坏误差具有最优的联合原态数与精度关系。320、324 行原式对应同一 Poisson 边界律及 2047 个相同许可源，511 阶以内的最坏误差摘要逐阶相同，全阶平方误差相差 1/261632。[原态、梯度探针与独立复核](LEAN_BUILD_EVIDENCE.txt#L32348)

总能量噪声的最佳稳定常数可由原态点对精确求得。一维 Poisson 的完整源场在一阶先验下具有分段精确误差，至多 M 次且总增益受限的自适应线性仪器由前 M 个余弦探针达到最优。固定单位半径的等能探针在 700、704 行实际冻结未决原式上给出相反档位；二者的全尺度稳定常数相同，第 1024 个共同模态的临界能量不同。[精确曲线、原态和两端源证书](LEAN_BUILD_EVIDENCE.txt#L32984)

本次收尾按原观测和目标的两张距离表检验了全部上下文的替换及固定链数的精确误差曲线。两份 Poisson 仪器在源球上有相同误差，在正交离散源上有不同的临界能量。1688 与 1692 行两份冻结未决原式各回读一端，否定证书由原行核验 98 步。[原距离、等谱仪器与原行证书](LEAN_BUILD_EVIDENCE.txt#L33967)

## 编译摘要

| 检查 | 实测结果 |
| --- | --- |
| 清洁构建 | 281 个 Lake 作业，274.382 秒，编译警告 0 条。[核验输出](LEAN_BUILD_EVIDENCE.txt#L19) |
| 内核重放 | 已分别重放数学库 `GAlgebra`、统一入口 `GAlgebraPlus` 和审计入口 `Audit`，并逐个重放命令行的三个支持模块。[核验输出](LEAN_BUILD_EVIDENCE.txt#L175) |
| 声明与公理 | 1371 个不同声明逐一执行 `#check` 及 `#print axioms`。[核验输出](LEAN_BUILD_EVIDENCE.txt#L184) |
| 内蕴事件回读 | 从三个四态漂移模型取得有符号回执，缺协议或缺叶时拒绝，空回执伪造通过的证明被内核拒绝。[核验输出](LEAN_BUILD_EVIDENCE.txt#L6689) |
| 物理五项 | 五份实际回执与其坐标均已回放，独立核验五个对照断言的否定并逐一拒绝相反断言。严格 C 的零相干对照与缺叶、缺协议的拒绝已核验。[核验输出](LEAN_BUILD_EVIDENCE.txt#L6707) |
| 逻辑、生命、信息与治理十三项 | 内核重放 15 份有符号事件回执，逐一证实对照命题的否定并拒绝反向断言。另验证缺少协议、缺少原子和不可行状态。第 43 项占三个事件键。[核验输出](LEAN_BUILD_EVIDENCE.txt#L6830) |
| 证书回放 | 八份固定原输入的裁决及完整 SHA-256 标识逐一相符，另核验父证书、未见区间、外部提议、零预算和篡改拒绝。[核验输出](LEAN_BUILD_EVIDENCE.txt#L6594) |
| 导出的 Lean 证明 | 九份文件各自从原输入重建图册，内核核验 `taskAccepts`、`taskHit` 和 `EndpointSpec`。将权 56 改为 55 后内核拒绝。[九份证明](LEAN_BUILD_EVIDENCE.txt#L6615) · [负对照](LEAN_BUILD_EVIDENCE.txt#L6635) |
| $P=NP$ 证明过程中的 3-SAT 二型回读 | 对照 768 个小公式的真值表、512 个容量图的独立匹配答案。另核验容量不足、影点奇偶环、归约像与超预算判定位。对 2048 次蕴含输入与 640 次一般输入的方程点值查询，分别与固定坐标的独立最小距离对照，另验剩余域内路径两端和奇环。三阶表测试覆盖 128 个四变量公式、33,280 个更新表项，以及归约两端进入剩余域的四组原始输入。仿射拼接另与 256 对子空间的独立交空间、768 个原始小公式和 128 个五变量混合系统的真值对照，复验四组棱柱的奇偶电荷和稠密子句的预算耗尽。新的函数位消去与 Horn 分支对照 768 个公式的真值和独立取向，另核验 278 张运算表、1024 组扩展位赋值、稠密公式两端及四组未决域归约。[核验输出](LEAN_BUILD_EVIDENCE.txt#L7136) |
| 来源与映射 | 6 项 G 框架公开引文，469 项 TeX–Lean 映射涵盖基础谱 44 项和另列的 $P=NP$ 母命题。数学源码中有 1361 个公开定理。三份汇编与设计输入逐一核对摘要和实际定位。[核验输出](LEAN_BUILD_EVIDENCE.txt#L6850) |
| 文档与来源定位 | 首页和索引直接定位每个母题。核对现行 Markdown 的相对链接、片段、行号和研究文章格式。[核验输出](LEAN_BUILD_EVIDENCE.txt#L34794) |
| 原十四项结果 | 7 项双向等价、6 项充分回读、1 项精确读数。[核验输出](LEAN_BUILD_EVIDENCE.txt#L34787) |

六型求解逐项核验了独立边值场、原输入谓词、坐标运输、甲型和乙型的回读。两个有 128 个名字的原式分别给出三乙和四乙。[六场与全部小子空间对照](LEAN_BUILD_EVIDENCE.txt#L8312) · [128 变量的逐程序运行](LEAN_BUILD_EVIDENCE.txt#L8565)

共同仿射坐标的两轮二元求解已在 246 个原名的三乙、四乙两端复验。整体整数能量在同一批非坐标原式上判否并恢复了另一端的模型。另复验了两例原式在共同坐标与单行正定增强后仍未决。大围长、任意固定观测秩与固定增强行数的等价由正文证明。[共同坐标与原式回放](LEAN_BUILD_EVIDENCE.txt#L8625) · [端口与整数能量复核](LEAN_BUILD_EVIDENCE.txt#L9315)

共享端口写回已在 112、120 行的旧未决对和 1536 行的三点连通原式上重放。各含 288 个物理子句的一对原式有相反答案，两端均给出逐行可行的严格正定有理矩阵。固定观测秩、九度高围长和全局二阶矩的归约在正文证明。[原式端口证书](LEAN_BUILD_EVIDENCE.txt#L9917) · [有理矩、度界与径向矩](LEAN_BUILD_EVIDENCE.txt#L10426)

私有边界取交恢复了四位奇偶约束。320 行的两端在冻结程序中均属乙型，4096 行的否定端回放 1536 条蕴含并约消 64 条奇偶行。高围长九度承诺内的可解族以及任意边界的秩下界由正文证明。[原式奇偶与对偶直和](LEAN_BUILD_EVIDENCE.txt#L10840)

四点分隔恢复了全九度原式中的奇偶方程。2520、3528 子句的肯定端与否定端均在独立副本回放。另有各 456 子句的两份原式，冻结判门与本节入口均未决。[五块求值与原始证书](LEAN_BUILD_EVIDENCE.txt#L11604)

部分赋值删除外部行后，重新计算的边界可读出完全五点连通全九度输入的奇偶根值。7920、11088 子句的两端均从原式回放。十九点的未决模板没有可删行。[重新求图与原字回放](LEAN_BUILD_EVIDENCE.txt#L12209)

带基数的割代价场从原子句读出仿射三元系的两端。十九、二十七、八十一点的肯定和否定证书在独立副本回放，删除覆盖对、绕路或原赋值的对照分别被拒绝。正代价图中可付费的低代价割数与森林分解界见正文。[割代价与原式证书](LEAN_BUILD_EVIDENCE.txt#L12539)

两位自旋的最低值可逐外部字检验，整组多数可回读没有可合并对的原式。每端含 155376 个原子句的两份输入，在 61425 对均无法合并时仍得到相反结论。独立 Lean 回放核验肯定原字与否定端的 117 个组块，拒绝改动原字、缺对或来源行的三份对照。[两位最低值与多数纤维](LEAN_BUILD_EVIDENCE.txt#L13214)

共同下降可以同时处理平手翻转，外部场按实际原子句核对负端。2592、6048 子句的两端均在独立副本回放。另有两份 1296 子句公式在两种次序均超限，有解端核对原赋值，无解端独立核对二十六个矛盾叶。唯一一错归约验证原模型的一一延拓、两组距离参数以及实际稀疏输入。[外部场与唯一一错归约](LEAN_BUILD_EVIDENCE.txt#L13969)

三次相位直接从两份 1296 子句原式求得两个与零个模型。成功求值的非零场数峰值为 1107 和 620，经原二文字互达商降到 240 和 190。独立原式分支计数逐一相符。另核对六位的全部 2825 个方向空间，以及有 800 行而峰值为 601 的连通正反两端。全局奇偶修复另核验 2048 行复制原式的正反端与 276 份局部真值表。[三次相位与截面秩](LEAN_BUILD_EVIDENCE.txt#L14848)

二次约束可从原子句消去公共平移并恢复有限域。在余维一的两端，17 维原式分别得到 131072 个和零个模型。另以 174 份原式逐一对照穷举，70 份原式以独立线性系统逐纤维核验不限余维的精确读数。历史程序对 851、879 行两份原式均返回未决，新入口分别得到 256 个和零个模型。[二次约束、乘法恢复与迹判定](LEAN_BUILD_EVIDENCE.txt#L15564)

任意仿射耦合的域乘积对所有右端均有奇数个约化原像。平方零层在两份各含 587 行且冻结程序未决的原式上，分别回读 8192 个和零个模型。两次观测的匹配判据从两份 2839 行原式得到相反结论，三次观测的全域归约核对原字的唯一剩余类延拓。[极化中心与有符号观测](LEAN_BUILD_EVIDENCE.txt#L16639)

整数格和单位盒的共同根读出 290、540、1280 行三组原式的正反两端。冻结程序对 290、540 行的两组均未决。两份模三否定证书分别回放 55 和 253 个来自原行的位点。等模与固定删列的统一求解、二坐标投影的局限、单坐标越界归约见正文。[整数盒与原式证书](LEAN_BUILD_EVIDENCE.txt#L18562)

私有选择投影判清四份上轮仍停在分数顶点的冻结未决原式。455、530 行的否定端分别由 Lean 从原子句回放 175 和 232 条推论，400、468 行的肯定端交回原字。另核验 7055 行的两端及 96 位比较器的有限群区分界。[私有选择、热读数与群商](LEAN_BUILD_EVIDENCE.txt#L20441)

互补割对上轮停在分数顶点的 98、785 行两组原式读出相反端点。Lean 从原行回放 57、309 条否定推论。连通长链在 1022 行时仍只需 17 或 7 次割，二十五个七线块共享一位时可分开支付各块费用。12 月 5 日补核了固定判定程序。112 行两端直接执行，294、785 行各对原式由 Lean 证明逐输入等值的证书求值，三对均返回未决，互补割均区分了肯否。九位原式排除任意正对角权下的钝角超基。[互补割与格超基](LEAN_BUILD_EVIDENCE.txt#L22166)

三色相位使原式的两个端点可从双坐标边界回读。各 284 行的两份输入在上版求解器与固定判门中均未决，现可交回原字或从原行回放 1249 条否定推论。共边的十三个七线块各端有 3236 行，每袋七个相位。任意三文字原式到两侧匹配图的整组回读已作 Lean 核验。[三色相位的独立复核](LEAN_BUILD_EVIDENCE.txt#L23900)

三位边值即使每张二位投影都满、整域始终可行，其同色格仍可编码任意原式。已核验 64 个共享原位、各含 17736 条子句的奇偶两端。673、524 行的两组冻结未决原式均有从原行回放的肯否结果，否定回放分别为 6995、11377 步。[三位边界的独立记录](LEAN_BUILD_EVIDENCE.txt#L25088)

给定逐行二维向量场可恢复原模型。任意原式都有五个线外名字、三条三维四项式的等价整核。已从各 11722 条原行求得匹配两端，并从各 63504 条原行恢复模型或证得最少违行一条。4096 行的否定端通过一对端位修复了有负方向的能隙。620、1138 行的两组肯否原式均由冻结程序确认未决。[六方向与整数证书的独立复核](LEAN_BUILD_EVIDENCE.txt#L26241)

六型的两次上卷在冻结未决域内合并了新的肯否回执。两份各 194 条原子句的输入，区间场最优残差分别为零和七分之一。两份各 206 条原子句的输入均有 $2^{50}$ 条候选路径，每张边值表容量三或四即可判清。独立 Lean 核验两份原字及否定端的 66、6 条推论。[原式、冻结回执与区间场的独立回放](LEAN_BUILD_EVIDENCE.txt#L28368)

双端距离场从两份冻结未决原式分别回读了肯定和否定端，最优残差为零与九十七分之一。肯定证书逐条满足 320 条原子句，否定证书从 324 条原子句回放 98 步推论。17 个相异度量点和 29 条紧行可强制对径端口在所有布尔解中相等。一般原式在全部整数权割不等式下仍保留两个根。[原式、距离表与独立复核](LEAN_BUILD_EVIDENCE.txt#L29980)

## 证明覆盖范围

**法空间内蕴回读不构成经典原题的附加条件。** 在原题假设内证得覆盖完整量词的母体见证，再施用同一输入上的已证正向回读，即证毕经典原题。定理 11.7 将原始类型化任务的可判定验收与同一合法图册中的行等式、列权符号和标量门禁逐项对照。[验收标准](GAlgebraPlus/README.md#验收标准) · [正式稿](GAlgebraPlus/parts/plus_engine.texinc) · [Lean 对照定理](GAlgebraPlus/lean/GAlgebra/PlusTheory.lean)

有理原子输入可在零轮搜索中认证两种局部化平方和对任意有理值测试非负。秩一第零截断的上侧余量为 $-11/135$，该截断对任意权向量都无法通过。全秩黎曼的矩判据已证。该路线尚未纳入本项登记陈述的是每个合法秩、每个实际自守纤维对所有实多项式的矩不等式。高斯极向算例在 $1\le X\le2$ 上的整段下界为 56，对应 Bernstein 权 $(56,80,96)$。实际周期中心的投影、逆界和共同窗随任务登记。[全秩回读](GAlgebraPlus/proof-index.md#proof-thm-grh-family-readback) · [任务与适用域](GAlgebraPlus/README.md#纯-lean-求解与理论对照) · [十四项登记](GAlgebraPlus/README.md#原十四项证明义务进度表)

继承的秩一声明、有限算术抽样另行运行。高度 192 的有限窗口抽样得到 `some (74, 84)`，变号检查得到 `some [true]`。[核验输出](LEAN_BUILD_EVIDENCE.txt#L6586)

八族 44 个母题均已按各自的题面、前提及见证验收。第 8、26 项与原十四项直接对应，按唯一编号净增 42 个母题。原十四项的 7 个双向等价、6 个充分回读和 1 个精确读数按具体原命题的量词登记。其中硬球联合极限已覆盖 Maxwell 平衡及所列宏观零场、相对扰动一致为 $o(\delta)$ 的合法非平衡制备。[八族逐项记录](GAlgebraPlus/proof-index.md#八族逐项验收) · [非平衡子域](GAlgebraPlus/proof-index.md#proof-thm-research-kinetic-entropy)

33 个母题有 35 条事件登记，分别为 18 个 A、5 个 B、8 个 AB、4 个 C。三个漂移模型、五个物理模型与其余十五个模型合计产生 23 份完整回执，覆盖 21 个母题。第 43 项占三个事件键。其余 12 条登记依赖所列协议、来源及有符号的原子观测。[分族统计](GAlgebraPlus/proof-index.md#各族的事件与有限模型) · [第 43 项](GAlgebraPlus/proof-index.md#event-43)

1371 个受审声明包括定理、定义和结构。映射表注明内核负责的步骤、正文的数学论证和经典输入。连续统假设条目由已给的两端模型回读不可证性，整数多项式条目调用丢番图表示定理。Yang–Mills 的谱隙判据已在识别出的理论和逐测试收敛下证成。四维原题尚未纳入本项登记陈述的是对每个紧单规范群 $G$，存在符合公理的非平凡四维连续理论，且该理论有正谱隙 $m_G>0$。[连续统假设](GAlgebraPlus/proof-index.md#fos-01) · [丢番图判定](GAlgebraPlus/proof-index.md#fos-10) · [Yang–Mills](GAlgebraPlus/proof-index.md#fos-25)

项目另列的经典母命题 $P=NP$ 目前待证。以下 3-SAT 推导与 G-PDE 构造均为这项母命题的中间结果。[母命题与验收](GAlgebraPlus/proof-index.md#pnp)

3-SAT 的容量回执在原输入上核验。对每个固定预算指数，当前候选的误判语言为 NP-完全，任意 3-CNF 都能以多项式位成本归约到其超预算域。Lean 核验归约的元数与可满足性双向回读，正式稿证明进入该域和费用上界。全域统一多项式见证仍待证。[数学证明](GAlgebraPlus/parts/sat_readback.texinc) · [Lean 归约](GAlgebraPlus/lean/GAlgebra/SatLift.lean)

G-PDE 的初值由原公式在给定赋值上的真值确定。Lean 核验差分方程的唯一解、精确阈值和终端回读。正式稿证明整个剩余域的统一多项式点值求解与 $P=NP$ 等价，给出蕴含子域的整数割解以及同号边覆盖下的位界。奇环使该实现产生指数多个分支，全域多项式见证仍待证。[唯一解与位成本](GAlgebraPlus/parts/sat_eikonal.texinc) · [纯 Lean 点值算法](GAlgebraPlus/lean/GAlgebra/SatEikonalCut.lean)

三阶表给出模型完备性和单步更新恒等式。在任意合法原始 3-CNF 上，Lean 将一次单位更新的指定格与原始可满足位双向对应。四个模型在各坐标上取得三票相同值时服从该值，平票按给定位取值。若这个运算保持模型，四个三位投影的读数就足以计算四位查询。正式稿给出多项式取向判定和不受这种运算保持的归约实例。当前登记为 1 项待证母命题、183 条所属推导。[原命题](GAlgebraPlus/proof-index.md#pnp) · [单格回读](GAlgebraPlus/lean/GAlgebra/SatGuard.lean#L377) · [四面合成](GAlgebraPlus/lean/GAlgebra/SatPatch.lean#L26)

在同一母命题的指定格上，Lean 已证从实际输入恢复源子句、仿射投影的四位奇偶判据，以及两侧子句在共同线性读数上的拼接。正式稿证明完整程序的位成本和三部子句族在任意顺序下的显式表下界。[求值定理](GAlgebraPlus/proof-index.md#proof-thm-pnp-affine-join) · [表示下界](GAlgebraPlus/proof-index.md#proof-prop-pnp-join-width)

Lean 对任意有限元数证明，六个与或输出使保持模型的一致运算在四个开关上共用同一输入投影。新程序从实际子句识别函数位并回算，在可翻转为 Horn 的核心上求最小模型，已核验每个实际返回的肯否答案。正式稿还证明任意 3-SAT 输入都可送至合成程序的未决域。[模型修复及回读](GAlgebraPlus/proof-index.md#proof-thm-pnp-wire-repair) · [全源归约](GAlgebraPlus/proof-index.md#proof-thm-pnp-wire-residual)

固定机器的每份肯定输出均在原变量上重新验证。Lean 核验预算方程的唯一解、成功描述的联合费用判据及加权码的复原。正式稿以三点变换的有限平均证明全部可满足三文字公式的编码界，并给出直接编码达到线性主项的公式族。该族另有同一个一步程序。原命题所需的全输入统一多项式界待证。[固定程序](GAlgebraPlus/proof-index.md#proof-thm-pnp-witness-clock) · [加权码](GAlgebraPlus/proof-index.md#proof-thm-pnp-model-code) · [长度下界](GAlgebraPlus/proof-index.md#proof-prop-pnp-witness-limit)

汉明球求解器对任意有限公式的肯定输出和完备性已由 Lean 核验。对不超过三文字的子句，正文核算覆盖表和球内搜索的全域位成本。正交方向表对每个赋值都有超过半数的一致位。复制后的严格优势可读回可行位。最少违反子句的规则在一族由任意源公式构造的输入上选错第一位。统一多项式时间选择仍待证。[汉明球时间界](GAlgebraPlus/proof-index.md#proof-thm-pnp-hamming-cover) · [正交选择](GAlgebraPlus/proof-index.md#proof-thm-pnp-direction-choice) · [误判域](GAlgebraPlus/proof-index.md#proof-prop-pnp-direction-score)

原赋值计数现已覆盖任意有限三文字公式和原名钉位。Lean 核验仿射投影、精确消元计数、截断和边界、任意源公式的三元支撑归约和奇偶环的双向判读。正文给出位时间、独占列与首个不同矩的精确值。另将钉位计数与 768 个原式的直接真值作对照，按原子句核验长度三与四的环首次出现矩差的阶数，并检查长度三至七的全部 248 个电荷串。这些是同一 PNP 母命题下的已证步骤。[计数定理](GAlgebraPlus/proof-index.md#proof-thm-pnp-affine-face-count) · [奇偶环](GAlgebraPlus/proof-index.md#proof-thm-pnp-cycle-moments)

窗口求解器从实际原子句取全局仿射投影，逐轮登记奇偶方程。局部约束的写回、精确计数的坐标分拆和上一计数器的全输入一致性均已通过内核。实例包括重命名的含弦图、非连通图、七十个名字中只观察六个位的计数，以及 139 条 Steiner 子句的有限反证。独立程序穷尽这 31 个名字的 736281 个六变量窗口，逐一验证其非空行子集都至少多出两个邻接变量。固定宽度未决域的任意源归约及完整程序的节点下界见正文。[三条所属推导](GAlgebraPlus/proof-index.md#proof-thm-pnp-window-hull) · [源公式归约与有限反证](GAlgebraPlus/lean/GAlgebra/SatWindowObstruction.lean)

全局校验程序从原子句生成两位一组的仿射读数。Lean 核验严格正性对原式的两向回读、解的唯一性、傅里叶归一化和四点评价修复。独立真值对照覆盖 83 个小公式和 384 个校验系统，并复核 40 个相交平面的唯一缺点。23 顶点端口的两个相反实例各留下 294 条校验，31 变量的两份实际三元原式各留下 386 条。一般合并程序的位成本、实际原式的叶数和高圈长归约由正文证明。[全域解](GAlgebraPlus/proof-index.md#proof-thm-pnp-syndrome-spectrum) · [源公式与剩余难度](GAlgebraPlus/parts/sat_syndrome.texinc)

奇偶匹配的双向回读、原自旋能量与违反子句数的等式，以及同时合并互补门的逐赋值保真均经内核核验。原生匹配程序与独立枚举在不超过六个顶点的全部 33,868 个简单图上相符。两份各含 112 个三文字子句、311 条独立校验的原输入经父公式匹配分别得到肯定与否定。一般图实现、曲面求值及其位成本由正文证明。[程序实测](LEAN_BUILD_EVIDENCE.txt#L7136) · [匹配与自旋能量](GAlgebraPlus/parts/sat_parity_frame.texinc) · [原始子句回读](GAlgebraPlus/lean/GAlgebra/SatParitySpin.lean)

独立计算从原公式重建分裂图的割空间，并在 110 份含短行、空行、环或重边的输入上比较整个带符号自旋多项式。596 份固定原赋值的最小能量均符合违反数等式，1,472 个整数插值点的偶子图求和均与直接自旋求和相等。[独立计算与原始输出](LEAN_BUILD_EVIDENCE.txt#L7429) · [自旋多项式和适用域](GAlgebraPlus/proof-index.md#proof-thm-pnp-parity-spin)

带权原子句的零损失、辅助位的最小值、剩余网络的闭集投影与部分赋值延拓均有独立的 Lean 声明。对三个名字上的全部 256 种子句族，程序的翻转识别、最小值和全部原模型均逐一与直接枚举相符。160 个有向网络逐割核对了最大流及全部最优割。[原生对照](LEAN_BUILD_EVIDENCE.txt#L7136) · [可见模型回读](GAlgebraPlus/lean/GAlgebra/SatCutProjection.lean) · [最小割与判定位](GAlgebraPlus/proof-index.md#proof-thm-pnp-cut-energy)

任意合法原式到平衡三元公式的可满足性已由 Lean 双向核验。两份各有 1,224 行、465 个名字的输入均实际通过剥离与写回复核。该类否定输入需要试验 $2^n$ 个奇偶向量的计数由正文证明，其中 $n$ 为变量数。[归约与模板](GAlgebraPlus/lean/GAlgebra/SatCutObstruction.lean) · [独立秩计算与原始输出](LEAN_BUILD_EVIDENCE.txt#L7547) · [规范自由位的维数](GAlgebraPlus/proof-index.md#proof-thm-pnp-cut-residual)

边界表在 768 份原式、1,024 个五点图及二端口的全部可见赋值上核对。对相同的 768 份原式，给定名字范围内的最大支集逐一与独立三态枚举对照。两份 1,255 行的双连通原式均由预算内程序取得判定位。每份非空修复必须覆盖整链的结论另经 Lean 双向核验，72 个物理位的正反两例均原样到达剩余域。[原生正反对照](LEAN_BUILD_EVIDENCE.txt#L7136) · [最大支集与程序](GAlgebraPlus/lean/GAlgebra/SatScopedFixing.lean) · [全支集归约](GAlgebraPlus/proof-index.md#proof-thm-pnp-fixing-support)

二文字代换的模型回读与 768 份原式的全部赋值逐一核对。共同平移的高斯基也与同批原式所有翻转逐一核对。私有变量消元及平移截面在 448 与 3,584 行的实际三文字公式上恢复两端，418 行的正反原式则完整保留 124 个名字。独立实现另核对七个固定源模型下的 2,156,784 份双位查询，并在两份 62,272 行输入上逐行恢复源式。[原生正反对照](LEAN_BUILD_EVIDENCE.txt#L7136) · [原式双位查询与稀疏大例](LEAN_BUILD_EVIDENCE.txt#L7698) · [联合求解器](GAlgebraPlus/lean/GAlgebra/SatTranslationQuotient.lean) · [零平移剩余域](GAlgebraPlus/proof-index.md#proof-thm-pnp-rigid-parity)

独立代表程序从四份各有 418 行的带符号原式恢复出各自的 139 行源式。另在 1,212 份线性实例上核对全部 48,832 个子族的亏数，在 1,000 份多末端小图上核对全部可达点。Lean 核验误删外部取值、联合读数及超限转交的对照。另在 640 份仿射原式上逐例核对满秩核的模型数与乘积表秩。[原生对照](LEAN_BUILD_EVIDENCE.txt#L7136) · [全部子族与联合回代对照](LEAN_BUILD_EVIDENCE.txt#L7929) · [有限域回代](GAlgebraPlus/lean/GAlgebra/SatBooleanPullback.lean)

封卷时，以冻结回执保留六个原型，二、三甲合并为肯定域，一、四甲合并为否定域。原三乙、四乙中已从原式判清的实例分别写回两域。一般余域的确定性多项式位成本仍为同一项开放义务。完整奇异谱、单份报告的精确求解和对全体报告取最坏值的适用条件，分别列于论文及首页。[收尾验收](README.md#g-pde-求解能力边界收尾) · [原型合并](GAlgebraPlus/proof-index.md#proof-thm-pnp-interval-roll) · [同一原式的回执](GAlgebraPlus/proof-index.md#proof-thm-pnp-ordered-return)

## 文档审计

索引把定理中的直接文献链接列在对应证明行，并保留前言和附录中的独立引用。Hodge 条目标明次数界对固定簇、嵌入和余维的全部类共用。Wigner 条目标明两次采样判据的共同递推前提。历史文章将 11 月 28 日的 51 项输入定位到当日归档。[定理与核验范围](GAlgebraPlus/proof-index.md#定理构造与核验范围) · [Hodge](GAlgebraPlus/proof-index.md#fos-24) · [两次采样判据](GAlgebraPlus/proof-index.md#fos-39)

全仓证据链审计逐题列出已得见证与原问范围，文档复核同时比对八族归属、验收类型及每题的主定理、补充定理和事件链接。[全仓证据链审计](src/markdown/1795704572379_GAlgebraPlus%20所有证明义务的证据链审计.md#3-八个研究族的四十四项母题)

逐份文档和复核脚本的摘要以 `DOC` 开头，随原始证据归档。本节链接保留该次归档的指纹。当前入口文档由 `python -B audit/check_documentation.py --check-archive` 对照本版清单复核。[核验输出](LEAN_BUILD_EVIDENCE.txt#L34794)

## 公理依赖

同一声明只计一次。表中列出独立审计给出的完整传递集合。

| 传递公理集合 | 声明数 |
| --- | ---: |
| 空集 | 287 |
| `Classical.choice` | 3 |
| `Quot.sound` | 12 |
| `propext` | 133 |
| `Classical.choice`、`Quot.sound` | 2 |
| `Quot.sound`、`propext` | 267 |
| `Classical.choice`、`Quot.sound`、`propext` | 667 |
| **合计** | **1371** |

11 月 28 日的原始核验日志按原字节保存，历史研究文章的行号指向当日记录。[上次构建报告](audit/baselines/2026-11-28/LEAN_BUILD_REPORT.md) · [当日日志](audit/baselines/2026-11-28/LEAN_BUILD_EVIDENCE.txt)

本报告适用仓库级维护文档的 Apache License 2.0 许可。[许可范围](README.md#许可)
