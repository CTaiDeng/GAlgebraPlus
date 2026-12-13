# GAlgebraPlus

<a id="项目目的"></a>

GAlgebraPlus 收录 G 代数法空间、G-PDE 分型求解与回读的 TeX 正式稿、Lean 4 工程和可执行示例。按研究对象查找证据，可从八族编号 1–44 或单列的 PNP 进入。每条定理映射列出 TeX 位置、Lean 声明、完整类型与公理输出。[45 项研究对象](GAlgebraPlus/proof-index.md#研究对象证据索引) · [正式稿 PDF](GAlgebraPlus_lawspace_proofs.pdf) · [TeX 入口](GAlgebraPlus_lawspace_proofs.tex)

> **数学证据与独立评价声明**
>
> 本项目公开 G 理论的数学论证、Lean 形式化构造、定理实际类型、证明项及公理依赖。
>
> Lean 内核核验确认给定定义、公理与前提下证明项的逻辑有效性。母体构造的数学合理性及其与经典原命题的对应关系，以相应数学论证为依据。
>
> 在原题的数学基础与原始假设内，若取得覆盖完整量词的母体证明 $\pi:M$ 及保结构、保量词的正向回读 $D:M\Rightarrow P$，则 $D(\pi):P$。
>
> 研究者可独立复核上述数学证据，自主评价相关理论、形式化构造及证明路径，并保留各自的理论偏好与采信判断。

## 阅读入口

<a id="两族证明义务"></a>

| 查找内容 | 入口 |
| --- | --- |
| <a id="证明世界观与分层验收"></a><a id="跨域证明的判定与求解"></a>定理及所用数学输入 | [正文与声明逐条映射](GAlgebraPlus/proof-index.md#定理构造与核验范围) · [机器可读 JSON](GAlgebraPlus/proof-map.json) |
| <a id="全秩谱型与经典黎曼猜想"></a>定理的参数、证明项与公理 | [第 8 项的秩一回读](GAlgebraPlus/README.md#秩一回读) · [全包核验命令](GAlgebraPlus/README.md#复核) |
| <a id="原两族的十四项证明义务"></a><a id="已证法空间结果与原命题验收"></a><a id="分型见证及其覆盖域"></a>原十四项的量词、前件与回读 | [数学结构与正文位置](GAlgebraPlus/README.md#原十四项证明义务进度表) |
| <a id="经典母命题-pnp-的证明义务"></a><a id="经-3-sat-归约的二型-g-pde-证明过程"></a>PNP 的目标定义、包含关系与归约 | [PNP](GAlgebraPlus/proof-index.md#pnp) |
| <a id="数论与动力学的证书化混沌控制工具箱"></a>实例与运行 | [有限模型事件表](GAlgebraPlus/proof-index.md#各族的事件与有限模型) · [纯 Lean 求解与回放](GAlgebraPlus/README.md#纯-lean-求解与理论对照) |
| 理论溯源与版本引用 | [G 框架 Zenodo 记录](project_docs/README.md) · [正文引用位置](GAlgebraPlus/proof-index.md#正文引用位置) · [GAlgebraPlus 源码](https://github.com/CTaiDeng/GAlgebraPlus) |

<a id="数论族"></a><a id="动力学pde-族"></a>

## 八个研究族与四十四个母题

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

<a id="g-pde-求解能力边界收尾"></a>

## G-PDE 求解能力边界

2026-12-05 的收尾记录按原输入、观测、噪声、目标与位成本组织。解析估计见正式稿，求解实例按指定输入回放。[一般定理](GAlgebraPlus/parts/solver_boundary.texinc) · [整场回读](GAlgebraPlus/parts/joint_readback.texinc) · [总能量](GAlgebraPlus/parts/energy_readback.texinc) · [原态替换与奇异谱](GAlgebraPlus/parts/mode_order.texinc) · [运行入口](GAlgebraPlus/README.md#求解能力边界的收尾记录)

<a id="复核"></a>

## 构建与复核

使用 Python 3.11 或更高版本，在仓库根目录运行。Lean 工具链版本取自 [lean-toolchain](GAlgebraPlus/lean-toolchain)，构建记录见 [Lean 核验报告](LEAN_BUILD_REPORT.md)。

```powershell
Set-Location GAlgebraPlus
lake build
lake env lean lean/Audit.lean
Set-Location ..
python -B audit/check_mapping.py
python -B audit/check_obligations.py
python -B audit/check_documentation.py --check-archive
```

正式稿使用带 CJK 宏包的 pdfLaTeX。从根目录运行 `.\compile_notebook_tex.ps1 -TexTargets 'GAlgebraPlus_lawspace_proofs.tex' -OutputDir 'out/tex'`。[构建脚本](compile_notebook_tex.ps1)

## 理论来源与作者

正式稿的公开版本可按 Git 标签查阅。[GAlgebraPlus v4.1.0 源码](https://github.com/CTaiDeng/GAlgebraPlus/tree/v4.1.0) · [理论文献与各版 DOI](project_docs/README.md)

GAlgebraPlus v4.1 的推荐引用如下。

> Gao, Z. (2026). G 代数法空间富结构下的统一数学证明框架与 G-PDE 求解能力边界:八族障碍谱、分型求解、协变运输、证书化回读与 Lean 形式化(A Unified Mathematical Proof Framework and the Limits of G-PDE Solving Capability in Rich G-Algebra Law Spaces: Obstruction Spectra across Eight Research Families, Type-Specific Solution Methods, Covariant Transport, Certified Readback, and Lean Formalization) (Version v4.1). Zenodo. <https://doi.org/10.5281/zenodo.24956040>

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24956040.svg)](https://doi.org/10.5281/zenodo.24956040)

下列 DOI 对应继承的 GAlgebra v3.2 基线。

> Gao, Z. (2026). G 代数在数论与动力学/PDE 中的统一证明框架:分型求解、法空间回读与 Lean 形式化(A Unified G-Algebra Proof Framework for Number Theory and Dynamics/PDEs: Type-Specific Solution Methods, Law-Space Readback, and Lean Formalization) (Version v3.2). Zenodo. <https://doi.org/10.5281/zenodo.24626003>

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24626003.svg)](https://doi.org/10.5281/zenodo.24626003)

### 作者：GaoZheng（高政）

[作者博客](https://mymetamathematics.blogspot.com) · [![ORCID](https://orcid.org/sites/default/files/images/orcid_16x16.png) 0009-0008-3013-6626](https://orcid.org/0009-0008-3013-6626)

## 方法论与研究文章

- [G代数法空间的广义演化马鞍几何与广义相对论的黎曼几何：逻辑智能与物理质能的同调复形链构造](src/markdown/1797131640895_G代数法空间的广义演化马鞍几何与广义相对论的黎曼几何：逻辑智能与物理质能的同调复形链构造.md)
- [凸包络的内蕴式证明架构与G框架包络架构的五项结构](src/markdown/1796669211764_凸包络的内蕴式证明架构与G框架包络架构的五项结构.md)
- [原空间见证的适用边界：内蕴回读与无穷递归](src/markdown/1796678371791_原空间见证的适用边界：内蕴回读与无穷递归.md)
- [证明呈示的评价边界：隐性凸包络、准入规则与重复成本](src/markdown/1796678371795_证明呈示的评价边界：隐性凸包络、准入规则与重复成本.md)
- [跨域证明的完备性判定：求解在G母体与回读处的证毕](src/markdown/1795691852770_跨域证明的完备性判定：求解在G母体与回读处的证毕.md)
- [跨集合论的逻辑域：GAlgebra的证明世界观与方法论](src/markdown/1795693012000_跨集合论的逻辑域：GAlgebra的证明世界观与方法论.md)
- [GAlgebraPlus 所有证明义务的证据链审计](src/markdown/1795704572379_GAlgebraPlus%20所有证明义务的证据链审计.md)
- [法空间内蕴证明与经典原命题的无条件证明](src/markdown/1795785591720_法空间内蕴证明与经典原命题的无条件证明.md)
- [数论与动力学的联合应用价值：GAlgebra 的证书化混沌控制工具箱](src/markdown/1795796342743_数论与动力学的联合应用价值：GAlgebra%20的证书化混沌控制工具箱.md)
- [从广义黎曼猜想到经典黎曼猜想：GAlgebra 的高阶统一价值](src/markdown/1795796903721_从广义黎曼猜想到经典黎曼猜想：GAlgebra%20的高阶统一价值.md)

## 许可

版权所有 © 2026 GaoZheng（高政）。

| 材料 | 许可 |
| --- | --- |
| 原创代码（包括 Lean 形式化代码和仓库脚本）、构建和维护配置、仓库级维护文档 | [Apache License 2.0](LICENSE) |
| 正式稿的 TeX 与 PDF、TeX 分节及声明所列配套研究材料中的原创内容 | [CC BY-NC-ND 4.0 文稿许可](LICENSE-IP) |

引用内容、第三方材料及已有独立许可声明的材料遵循各自的权利和许可声明。
