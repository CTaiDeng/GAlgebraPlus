# GAlgebraPlus 纯 Lean 构建与核验报告

核验日期为 **2026-12-01（北京时间）**。本次以提交 `f644807` 上的工作树为输入，使用固定工具链 Lean 4.36.0，Lake 无第三方依赖。正式稿共 211 页。独立副本核对 79 项输入的 SHA-256。[完整输入清单](LEAN_BUILD_EVIDENCE.txt#L2845)

## 编译摘要

| 检查 | 实测结果 |
| --- | --- |
| 清洁构建 | 99 个 Lake 作业，39.876 秒，编译警告 0 条。[核验输出](LEAN_BUILD_EVIDENCE.txt#L19) |
| 内核重放 | 已分别重放数学库 `GAlgebra`、统一入口 `GAlgebraPlus` 和审计入口 `Audit`，并逐个重放命令行的三个支持模块。[核验输出](LEAN_BUILD_EVIDENCE.txt#L84) |
| 声明与公理 | 585 个不同声明逐一执行 `#check` 及 `#print axioms`。[核验输出](LEAN_BUILD_EVIDENCE.txt#L93) |
| 内蕴事件回读 | 从三个四态模型取得有符号回执，缺协议或缺叶时拒绝，空回执伪造通过的证明被内核拒绝。[核验输出](LEAN_BUILD_EVIDENCE.txt#L2820) |
| 证书回放 | 八份固定原输入的裁决及完整 SHA-256 标识逐一相符，另核验父证书、未见区间、外部提议、零预算和篡改拒绝。[核验输出](LEAN_BUILD_EVIDENCE.txt#L2725) |
| 导出的 Lean 证明 | 九份文件各自从原输入重建图册，内核核验 `taskAccepts`、`taskHit` 和 `EndpointSpec`。将权 56 改为 55 后内核拒绝。[九份证明](LEAN_BUILD_EVIDENCE.txt#L2746) · [负对照](LEAN_BUILD_EVIDENCE.txt#L2766) |
| 来源与映射 | 6 项公开引文，243 项 TeX–Lean 映射（含前三族 26 个母题），数学源码中 528 个公开定理。主线对有限零点核验的依赖为零。三份汇编与设计输入逐一核对摘要和实际定位。[核验输出](LEAN_BUILD_EVIDENCE.txt#L2838) |
| 原十四项结果 | 7 项双向等价、6 项充分回读、1 项精确读数。[核验输出](LEAN_BUILD_EVIDENCE.txt#L2926) |

## 证明覆盖范围

定理 11.7 将原始类型化任务的可判定验收与同一合法图册中的行等式、列权符号和标量门禁逐项对照。在给定覆盖原假设、域和量词的母体提升及正向回读时，由同一见证推出原命题。[正式稿](GAlgebraPlus/parts/plus_engine.texinc) · [Lean 对照定理](GAlgebraPlus/lean/GAlgebra/PlusTheory.lean)

有理原子输入可在零轮搜索中认证两种局部化平方和对任意有理值测试非负。秩一第零截断的上侧余量为 $-11/135$，该截断对任意权向量都无法通过。实际全秩纤维的矩识别和全域见证依其定理前提取用。高斯极向算例在 $1\le X\le2$ 上的整段下界为 56，对应 Bernstein 权 $(56,80,96)$。实际周期中心的投影、逆界和共同窗随任务登记。[任务与适用域](GAlgebraPlus/README.md#纯-lean-求解与理论对照) · [十四项登记](GAlgebraPlus/README.md#原十四项证明义务进度表)

继承的秩一声明、有限算术抽样另行运行。高度 192 的有限窗口抽样得到 `some (74, 84)`，变号检查得到 `some [true]`。[核验输出](LEAN_BUILD_EVIDENCE.txt#L2717)

全仓按八族登记 44 个唯一母题，分布为 7、8、11、6、5、2、3、2。前三族 26 项有逐项验收记录，后五族 18 项已分类。第 8、26 项与原十四项直接对应，按母题主归属计净增 24 个。正式稿与两份 Markdown 总表已逐个核对名称、编号和顺序。[八族母题总表](GAlgebraPlus/proof-index.md#八个研究族与四十四个母题)

前三族余下 15 项的内蕴事件验收覆盖 8 个 A 型、3 个 B 型和 4 个 AB 型。内核从三个具体四态模型独立取得完整 B 型回执。对应原对象新增 12 个双向等价和 2 个精确读数，第 8 项沿用已有数论回读。原问的无条件结论依赖各行列明的实际见证。[十五项回读](GAlgebraPlus/proof-index.md#十五项内蕴回读验收) · [二十六项验收](GAlgebraPlus/proof-index.md#前三族逐项验收)

## 公理依赖

同一声明只计一次。表中列出独立审计给出的完整传递集合。

| 传递公理集合 | 声明数 |
| --- | ---: |
| 空集 | 146 |
| `Quot.sound` | 5 |
| `propext` | 50 |
| `Classical.choice`、`Quot.sound` | 1 |
| `Quot.sound`、`propext` | 69 |
| `Classical.choice`、`Quot.sound`、`propext` | 314 |
| **合计** | **585** |

11 月 28 日的原始核验日志按原字节保存，历史研究文章的行号指向当日记录。[上次构建报告](audit/baselines/2026-11-28/LEAN_BUILD_REPORT.md) · [当日日志](audit/baselines/2026-11-28/LEAN_BUILD_EVIDENCE.txt)

本报告适用仓库级维护文档的 Apache License 2.0 许可。[许可范围](README.md#许可)
