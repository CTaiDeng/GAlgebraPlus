# GAlgebraPlus 纯 Lean 构建与核验报告

核验日期为 **2026-11-30（北京时间）**。本次以提交 `5e99711` 上的工作树为输入，使用固定工具链 Lean 4.36.0，Lake 无第三方依赖。正式稿共 177 页。独立副本核对 71 项输入的 SHA-256。[完整输入清单](LEAN_BUILD_EVIDENCE.txt#L2413)

## 编译摘要

| 检查 | 实测结果 |
| --- | --- |
| 清洁构建 | 91 个 Lake 作业，39.691 秒，编译警告 0 条。[核验输出](LEAN_BUILD_EVIDENCE.txt#L19) |
| 内核重放 | 已分别重放数学库 `GAlgebra`、统一入口 `GAlgebraPlus` 和审计入口 `Audit`，并逐个重放命令行的三个支持模块。[核验输出](LEAN_BUILD_EVIDENCE.txt#L80) |
| 声明与公理 | 479 个不同声明逐一执行 `#check` 及 `#print axioms`。[核验输出](LEAN_BUILD_EVIDENCE.txt#L89) |
| 证书回放 | 八份固定原输入的裁决及完整 SHA-256 标识逐一相符，另核验父证书、未见区间、外部提议、零预算和篡改拒绝。[核验输出](LEAN_BUILD_EVIDENCE.txt#L2311) |
| 导出的 Lean 证明 | 九份文件各自从原输入重建图册，内核核验 `taskAccepts`、`taskHit` 和 `EndpointSpec`。将权 56 改为 55 后内核拒绝。[九份证明](LEAN_BUILD_EVIDENCE.txt#L2332) · [负对照](LEAN_BUILD_EVIDENCE.txt#L2352) |
| 来源与映射 | 6 项公开引文，177 项 TeX–Lean 映射，数学源码中 436 个公开定理。主线对有限零点核验的依赖为零。三份汇编与设计输入逐一核对摘要和实际定位。[核验输出](LEAN_BUILD_EVIDENCE.txt#L2406) |
| 十四项结果 | 7 项双向等价、6 项充分回读、1 项精确读数。[核验输出](LEAN_BUILD_EVIDENCE.txt#L2486) |

## 证明覆盖范围

定理 11.7 将原始类型化任务的可判定验收与同一合法图册中的行等式、列权符号和标量门禁逐项对照。在给定覆盖原假设、域和量词的母体提升及正向回读时，由同一见证推出原命题。[正式稿](GAlgebraPlus/parts/plus_engine.texinc) · [Lean 对照定理](GAlgebraPlus/lean/GAlgebra/PlusTheory.lean)

有理原子输入可在零轮搜索中认证两种局部化平方和对任意有理值测试非负。秩一第零截断的上侧余量为 $-11/135$，该截断对任意权向量都无法通过。实际全秩纤维的矩识别和全域见证依其定理前提取用。高斯极向算例在 $1\le X\le2$ 上的整段下界为 56，对应 Bernstein 权 $(56,80,96)$。实际周期中心的投影、逆界和共同窗随任务登记。[任务与适用域](GAlgebraPlus/README.md#纯-lean-求解与理论对照) · [十四项登记](GAlgebraPlus/README.md#整体证明义务完成进度表)

继承的秩一声明、有限算术抽样另行运行。高度 192 的有限窗口抽样得到 `some (74, 84)`，变号检查得到 `some [true]`。[核验输出](LEAN_BUILD_EVIDENCE.txt#L2303)

## 公理依赖

同一声明只计一次。表中列出独立审计给出的完整传递集合。

| 传递公理集合 | 声明数 |
| --- | ---: |
| 空集 | 118 |
| `Quot.sound` | 5 |
| `propext` | 38 |
| `Classical.choice`、`Quot.sound` | 1 |
| `Quot.sound`、`propext` | 51 |
| `Classical.choice`、`Quot.sound`、`propext` | 266 |
| **合计** | **479** |

11 月 28 日的原始核验日志按原字节保存，历史研究文章的行号指向当日记录。[上次构建报告](audit/baselines/2026-11-28/LEAN_BUILD_REPORT.md) · [当日日志](audit/baselines/2026-11-28/LEAN_BUILD_EVIDENCE.txt)

本报告适用仓库级维护文档的 Apache License 2.0 许可。[许可范围](README.md#许可)
