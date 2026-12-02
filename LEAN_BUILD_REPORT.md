# GAlgebraPlus 纯 Lean 构建与核验报告

核验日期为 **2026-12-02（北京时间）**。在提交 `46851a7` 的工作树上，以 Lean 4.36.0 从独立副本清洁构建并重放内核。正式稿共 226 页。归档 96 项输入，独立副本的 49 项 Lean 源码及构建输入和 10 份实例与工作树逐字节相同。[完整输入清单](LEAN_BUILD_EVIDENCE.txt#L3358)

## 编译摘要

| 检查 | 实测结果 |
| --- | --- |
| 清洁构建 | 115 个 Lake 作业，39.089 秒，编译警告 0 条。[核验输出](LEAN_BUILD_EVIDENCE.txt#L19) |
| 内核重放 | 已分别重放数学库 `GAlgebra`、统一入口 `GAlgebraPlus` 和审计入口 `Audit`，并逐个重放命令行的三个支持模块。[核验输出](LEAN_BUILD_EVIDENCE.txt#L92) |
| 声明与公理 | 655 个不同声明逐一执行 `#check` 及 `#print axioms`。[核验输出](LEAN_BUILD_EVIDENCE.txt#L101) |
| 内蕴事件回读 | 从三个四态漂移模型取得有符号回执，缺协议或缺叶时拒绝，空回执伪造通过的证明被内核拒绝。[核验输出](LEAN_BUILD_EVIDENCE.txt#L3190) |
| 物理五项 | 五份实际回执与其坐标均已回放，独立核验五个对照断言的否定并逐一拒绝相反断言。严格 C 的零相干对照与缺叶、缺协议的拒绝已核验。[核验输出](LEAN_BUILD_EVIDENCE.txt#L3208) |
| 逻辑、生命、信息与治理十三项 | 内核重放 15 份有符号事件回执，逐一证实对照命题的否定并拒绝反向断言。另验证缺少协议、缺少原子和不可行状态。第 43 项占三个事件键。[核验输出](LEAN_BUILD_EVIDENCE.txt#L3331) |
| 证书回放 | 八份固定原输入的裁决及完整 SHA-256 标识逐一相符，另核验父证书、未见区间、外部提议、零预算和篡改拒绝。[核验输出](LEAN_BUILD_EVIDENCE.txt#L3095) |
| 导出的 Lean 证明 | 九份文件各自从原输入重建图册，内核核验 `taskAccepts`、`taskHit` 和 `EndpointSpec`。将权 56 改为 55 后内核拒绝。[九份证明](LEAN_BUILD_EVIDENCE.txt#L3116) · [负对照](LEAN_BUILD_EVIDENCE.txt#L3136) |
| 3-SAT 的二型回读 | 两种判定和最终程序分别与 768 个小公式的直接见证对照。另验换位修复、交叉排除，以及四行三列的 4096 个代表。[核验输出](LEAN_BUILD_EVIDENCE.txt#L3456) |
| 来源与映射 | 6 项 G 框架公开引文，266 项 TeX–Lean 映射，覆盖八族 44 个母题。数学源码中有 604 个公开定理。三份汇编与设计输入逐一核对摘要和实际定位。[核验输出](LEAN_BUILD_EVIDENCE.txt#L3351) |
| 文档与来源定位 | 首页和索引直接定位每个母题。核对现行 Markdown 的相对链接、片段、行号和研究文章格式。[核验输出](LEAN_BUILD_EVIDENCE.txt#L3527) |
| 原十四项结果 | 7 项双向等价、6 项充分回读、1 项精确读数。[核验输出](LEAN_BUILD_EVIDENCE.txt#L3521) |

## 证明覆盖范围

**法空间内蕴回读不构成经典原题的附加条件。** 在原题假设内证得覆盖完整量词的母体见证，再施用同一输入上的已证正向回读，即证毕经典原题。定理 11.7 将原始类型化任务的可判定验收与同一合法图册中的行等式、列权符号和标量门禁逐项对照。[验收标准](GAlgebraPlus/README.md#验收标准) · [正式稿](GAlgebraPlus/parts/plus_engine.texinc) · [Lean 对照定理](GAlgebraPlus/lean/GAlgebra/PlusTheory.lean)

有理原子输入可在零轮搜索中认证两种局部化平方和对任意有理值测试非负。秩一第零截断的上侧余量为 $-11/135$，该截断对任意权向量都无法通过。全秩黎曼的矩判据已证。该路线内部待证的是每个合法秩、每个实际自守纤维对所有实多项式的矩不等式。高斯极向算例在 $1\le X\le2$ 上的整段下界为 56，对应 Bernstein 权 $(56,80,96)$。实际周期中心的投影、逆界和共同窗随任务登记。[全秩回读](GAlgebraPlus/proof-index.md#proof-thm-grh-family-readback) · [任务与适用域](GAlgebraPlus/README.md#纯-lean-求解与理论对照) · [十四项登记](GAlgebraPlus/README.md#原十四项证明义务进度表)

继承的秩一声明、有限算术抽样另行运行。高度 192 的有限窗口抽样得到 `some (74, 84)`，变号检查得到 `some [true]`。[核验输出](LEAN_BUILD_EVIDENCE.txt#L3087)

八族 44 个母题均已按各自的题面、前提及见证验收。第 8、26 项与原十四项直接对应，按唯一编号净增 42 个母题。原十四项的 7 个双向等价、6 个充分回读和 1 个精确读数按具体原命题的量词登记。其中硬球联合极限已覆盖 Maxwell 平衡及所列宏观零场、相对扰动一致为 $o(\delta)$ 的合法非平衡制备。[八族逐项记录](GAlgebraPlus/proof-index.md#八族逐项验收) · [非平衡子域](GAlgebraPlus/proof-index.md#proof-thm-research-kinetic-entropy)

33 个母题有 35 条事件登记，分别为 18 个 A、5 个 B、8 个 AB、4 个 C。三个漂移模型、五个物理模型与其余十五个模型合计产生 23 份完整回执，覆盖 21 个母题。第 43 项占三个事件键。其余 12 条登记依赖所列协议、来源及有符号的原子观测。[分族统计](GAlgebraPlus/proof-index.md#各族的事件与有限模型) · [第 43 项](GAlgebraPlus/proof-index.md#event-43)

655 个受审声明包括定理、定义和结构。映射表注明内核负责的步骤、正文的数学论证和经典输入。连续统假设条目由已给的两端模型回读不可证性，整数多项式条目调用丢番图表示定理。Yang–Mills 的谱隙判据已在识别出的理论和逐测试收敛下证成。四维原题待证的是对每个紧单规范群 $G$，存在符合公理的非平凡四维连续理论，且该理论有正谱隙 $m_G>0$。[连续统假设](GAlgebraPlus/proof-index.md#fos-01) · [丢番图判定](GAlgebraPlus/proof-index.md#fos-10) · [Yang–Mills](GAlgebraPlus/proof-index.md#fos-25)

3-SAT 的正判定回读保留原赋值；代表全部排除时读回不可满足。正式稿证明指定子域的多项式位界，并给出修复后仍须枚举全部代表的三列输入族。全体 3-SAT 的统一多项式时钟仍待证。[数学证明](GAlgebraPlus/parts/sat_readback.texinc) · [Lean 程序与回读声明](GAlgebraPlus/lean/GAlgebra/SatReadback.lean)

## 文档审计

索引把定理中的直接文献链接列在对应证明行，并保留前言和附录中的独立引用。Hodge 条目标明次数界对固定簇、嵌入和余维的全部类共用。Wigner 条目标明两次采样判据的共同递推前提。历史文章将 11 月 28 日的 51 项输入定位到当日归档。[定理与核验范围](GAlgebraPlus/proof-index.md#定理构造与核验范围) · [Hodge](GAlgebraPlus/proof-index.md#fos-24) · [两次采样判据](GAlgebraPlus/proof-index.md#fos-39)

全仓证据链审计逐题列出已得见证与原问范围，文档复核同时比对八族归属、验收类型及每题的主定理、补充定理和事件链接。[全仓证据链审计](src/markdown/1795704572379_GAlgebraPlus%20所有证明义务的证据链审计.md#3-八个研究族的四十四项母题)

逐份文档和复核脚本的摘要以 `DOC` 开头，随原始证据归档。在仓库根目录运行 `python -B audit/check_documentation.py --check-archive` 可复验这些输入。[核验输出](LEAN_BUILD_EVIDENCE.txt#L3527)

## 公理依赖

同一声明只计一次。表中列出独立审计给出的完整传递集合。

| 传递公理集合 | 声明数 |
| --- | ---: |
| 空集 | 162 |
| `Classical.choice` | 1 |
| `Quot.sound` | 8 |
| `propext` | 56 |
| `Classical.choice`、`Quot.sound` | 2 |
| `Quot.sound`、`propext` | 78 |
| `Classical.choice`、`Quot.sound`、`propext` | 348 |
| **合计** | **655** |

11 月 28 日的原始核验日志按原字节保存，历史研究文章的行号指向当日记录。[上次构建报告](audit/baselines/2026-11-28/LEAN_BUILD_REPORT.md) · [当日日志](audit/baselines/2026-11-28/LEAN_BUILD_EVIDENCE.txt)

本报告适用仓库级维护文档的 Apache License 2.0 许可。[许可范围](README.md#许可)
