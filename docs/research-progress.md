# 几何分析研究进度

截至 2026-12-03，**第一阶段基线**登记的本地文献定理为 **0 项**。该阶段交付 Mathlib 和 Qin 各两个几何端点，四个下游用例均经 `import LeanGeometry` 调用原定理。该阶段没有新增本地公开数学结果或数学桥接。

**PR #3 交付的文献结果为 2 项**，分别是 Huisken（1990）的定理 3.1（普通流的单调公式）和推论 3.2（重标度流的单调公式）。第三条 Lean 声明 `rescaledArea_derivative_of_ordinary` 将 3.2 直接应用于按式 (3) 重标度的普通流，归入推论 3.2。

## 第一阶段 · 几何公共接口

PR 基线为 `dec193a9667f12b12db1bf480d620c8570bd59ee`。开始时工作树干净，库内有两个建库样例；逐项检查未跟踪文件和项目目录，未发现 Huisken1990 文件。基础构建为 1151 jobs，测试为 1152 jobs，均通过。原有声明、Skills 及技术规范保留原版。

| 来源与端点 | 已核对的对象与适用范围 | 已验证的使用方式 |
| --- | --- | --- |
| Mathlib · `norm_tangentSpace_vectorSpace` | 实内积空间上的标准切丛度量及切空间到环境空间的自然同构 | 将环境范数上界传给切向量 |
| Mathlib · `CovariantDerivative.torsion_leviCivitaConnection_eq_zero` | 有限维模型、C² 流形、C¹ 切丛度量，挠率取 ∇ₓY − ∇ᵧX − [X,Y] | 对给定点与两条切向量求挠率值 |
| Qin · `DifferentialGeometry.metric_inner_self_nonneg` | C∞ 实流形、显式光滑度量、任意点与切向量 | 将非负性传给 Mathlib 的 `Real.sq_sqrt`，恢复度量二次型 |
| Qin · `CovariantDerivative.trivial_apply` | 一般非平凡赋范域上的平凡向量丛，任意截面和点，采用全域流形导数 | 将协变导数改写为 `mvfderiv` 后沿给定切向量求值 |

独立复核对照了固定源码、意义相关的定义与 `#check @` 参数；未开展论文定理冻结审计。上述四个几何端点及辅助引理 `Real.sq_sqrt` 的 `#print axioms` 各为 `[propext, Classical.choice, Quot.sound]`。两个既有结果的公理见下表。[实际应用与七项 assert_no_sorry](../test/LeanGeometryTests.lean) · [声明的精确类型和源链接](upstreams.json)

**版本与重建。** 项目沿用 Lean 4.35.0 与原有九个 Git pin。独立依赖变更 `3084b050856dd8c98371593fea8c460ed48c9ff3` 增加官方 Qin 及仓内相对路径包 `QinCompat`。原版叶模块的失败、源码迁移补丁与许可证可从同一版本取得。实际解析的 10 个 Git 包全部与锁定 SHA/URL 匹配，工作树干净。[完整锁](../lake-manifest.json) · [原版失败和构建方式](qin-integration.md)

| 检查 | 本轮结果 |
| --- | --- |
| `lake build --wfail`、`lake test`、`lake test --wfail` | 正式库 2920 jobs，测试 2921 jobs，均通过 |
| 单文件与公理 | 两个主题入口和测试文件独立编译通过；从仅导入根入口和测试工具的探针读取公理，七项断言通过 |
| 空目录重建 | 仅复制发布所需的源码和配置，无旧 `.lake`。官方缓存取得 2896 项；根库和测试再次通过。一次 Git HTTP 503 经原命令重试恢复 |
| 独立下游 | 仅声明一个 LeanGeometry Git 依赖，从空目录解析 manifest。普通构建完成 2923 jobs，执行几何调用、五个公理检查和断言。嵌套相对路径包由 Lake 定位 |
| Skills 与模块 | `python3 .agents/scripts/verify_repository.py` 验证 12 个 Skills；项目库、测试和适配包 Lake 配置的模块检查通过。与 PR 基线比较，`.agents/`、`AGENTS.md` 无差异 |

架构 Skill 的额外全树扫描在原始基线与本轮均返回 1，唯一诊断为 <code>.agents/skills/lean-orchestrator/scripts/StmtCheckDriver.lean: not a module (the first token after comments must be `module`)</code>。该文件是 Skills 自带的独立标准输入驱动。正式构建及其导入链均不依赖它。

**第一阶段结束时的计划。** 从一个实际消费点选择曲率或测地线端点，先检查已有 Mathlib API，再核对秦库相应文件的传递依赖。涉及浸入和面积时，先选定诱导度量、平均曲率符号和 Hausdorff 归一化，再决定所需桥接。当时 OpenGA、TauCeti 与 Scott 两库均处于源码调查阶段，其构建与公理核查尚未运行；GMT-stack 用作文献索引。[知识图](knowledge-map.md) · [架构](architecture.md)

## 建库基线

两个既有样例用于复现构建、检查公共导入和读取公理依赖。样例可从 `import LeanGeometry` 访问。

| Lean 声明 | 验证内容 | `#print axioms` |
| --- | --- | --- |
| [LeanGeometry.undoUnitHorizontalTranslation](../LeanGeometry/Smoke.lean) | 整数格点横移一步再移回原处 | `propext` |
| [LeanGeometry.dist_le_two_mul_of_mem_closedBall](../LeanGeometry/ClosedBall.lean) | 同一闭球内两点的距离不超过两倍半径 | `propext`、`Classical.choice`、`Quot.sound` |

在仓库根目录运行 `lake build --wfail` 和 `lake test` 可复现编译与接口测试。分别执行 `lake env lean LeanGeometry/Smoke.lean` 和 `lake env lean LeanGeometry/ClosedBall.lean` 可重查上表的公理输出。[接口测试](../test/LeanGeometryTests.lean)

## 文献结果的记录格式

每个文献结果在此文件中建立一条可追溯记录。陈述审计可标记为待审、已确认或待复审，证明状态可标记为待证明、已编译或已复核。

| 字段 | 记录内容 |
| --- | --- |
| 研究目标与来源 | 数学问题，文献版本、精确页码和定理或公式编号 |
| Lean 声明 | 模块路径、完整导出名及对应的提交或 PR |
| 陈述审计 | 假设、定义、量词和常数依赖的核对结果，审阅者与审阅记录 |
| 证明与依赖 | 证明状态，关键 Mathlib 引理及项目内前置结果 |
| 验证证据 | 构建和测试命令、实际公理列表及证明复核意见 |
| 开放问题 | 与原文的差异、未完成的证明义务以及下一步 |

## Huisken 单调公式 3.1 和 3.2 已冻结

基线为 `898f3384407755fd54a62463bb320c46bb654e89`。来源为 Huisken，*Asymptotic behavior for singularities of the mean curvature flow*，JDG 31 (1990)，285–299 页。普通速度见 285 页 (1)，法向约定见 286 页，时空重标度与速度见 287 页 (3)–(4)，定理 3.1 见 288 页，证明与推论 3.2 见 289 页。所供 PDF 的 SHA-256 为 `af9d6ef507e0a0cc47267538c4959a469bea64e6672b85d0d9554994448d334e`。

### Huang 已确认冻结的声明

Huang 已确认冻结以下三条完整 Lean 声明，包括隐式参数和类型类。三个导出均在 `LeanGeometry.Huisken1990.SmoothHypersurfaceFlow` 下。前两条分别对应原文定理 3.1 和推论 3.2，第三条是 3.2 对按式 (3) 重标度的普通流的直接应用。[声明源码](../LeanGeometry/Huisken1990/NativeMonotonicity.lean#L87) · [公开接口测试](../test/LeanGeometryTests.lean#L73)

已审数学源码提交的 Git 树为 `3baf8e232748adc05bc9b4c507ad4e57ab1a3b71`。本次交付限于 3.1–3.2 及其几何桥接。3.4、3.5、5.4 和全部探索草稿均在交付范围之外。[已审提交 861fb94](https://github.com/FilSid/LeanGeometry/commit/861fb94e29f9d377ccf6d051668b56624c356646)

| 导出 | 量词与含义 |
| --- | --- |
| `gaussianArea_derivative` | 任意开放光滑时间域 U，普通速度 −Hν，每个属于 U 且 t < t₀ 的 t。原点中心，热核前因子为 (4π(t₀−t))^(−n/2)。 |
| `rescaledArea_derivative` | 任意满足 (4) 的重标度流，每个 s ∈ U。权重 exp(−‖F‖²/2)，耗散为 (H−⟨F,ν⟩)²。 |
| `rescaledArea_derivative_of_ordinary` | 给定普通流和 T、s，仅需 t = T−exp(−2s) ∈ U。以 λ = 1/√(2(T−t)) 构造 λF、其诱导面积和 λ⁻¹H，在 3.1 中取热核终时 t₀ = T 得 3.2。 |

材料流形非空、紧致、Hausdorff，采用全欧氏空间为模型的无边界光滑结构与 Borel 测度结构。环境空间为实欧氏 (n+1) 维空间。输入为光滑浸入族、全局光滑单位法向、由切空间上的迹表征的光滑标量平均曲率及材料速度。曲率向量为 −Hν。原文 n≥1，本声明对任意自然数 n 成立。导数是开放正则时间域中内点的双侧导数。单侧初始时刻的右导数需要单独陈述。核终时 t₀ 可任取。两条恒等式都无需奇点存在性或 Type I 曲率界。

289 页将重标度演化方程引作 (3)，其速度实际列在 287 页 (4)。推论左侧积分域印作 M̃ₜ，代码按求导变量和两侧的面积元取 M̃ₛ。平方的标量形式由 F⊥ = ⟨F,ν⟩ν 和 ‖ν‖ = 1 得到。

### 几何实现与验证

`exists_materialCoordinates` 从流形图中选出有限光滑开覆盖。`MaterialCoordinates.inducedMeasure` 在材料流形上拼接密度 √det(g) 的推前测度。换图利用欧氏 Jacobian 的绝对值。自交时不同材料点分别计入。`inducedMeasure_eq_withDensity` 与 `integral_inducedMeasure_eq_areaRatio` 在任意正则参考切片上给出实际移动面积的换元。[诱导测度](../LeanGeometry/Huisken1990/InducedMeasure.lean) · [测度比较](../LeanGeometry/Huisken1990/MeasureComparison.lean)

`toCompactFlowAtlas` 构造图上光滑单位分解、切向梯度、曲率迹与材料面积。`areaRatio_derivative` 由 Gram 行列式求导得到 ∂ₜJ = (nk−H²)J。`closedFirstVariation` 从逐图紧支集分部积分和重叠处分割梯度之和为零得到。`PaperRescaling` 证明面积按 λⁿ 缩放。`ScaledCurvature` 证明缩放保持浸入、λ⁻¹H 等于任意材料切基的法向导数迹、实际速度满足 (4)。[切片构造](../LeanGeometry/Huisken1990/SliceAtlas.lean) · [重标度](../LeanGeometry/Huisken1990/PaperRescaling.lean) · [重标度曲率](../LeanGeometry/Huisken1990/ScaledCurvature.lean)

独立审阅对照印刷页 285–289 及已编译源码，复核三个公开入口和几何桥接。复核源文件的 SHA-256 前缀为 `NativeMonotonicity 4b26a253e325`、`PaperRescaling 257d8a5f61d2`、`ScaledCurvature 1f5ed3262ed9`。

发布前使用 Lean 4.35.0 从空的项目构建目录重编译。`lake build --wfail` 通过（3197 个作业），`lake test` 通过。从 `import LeanGeometry` 重跑审阅包中的 `roots.lean`、`interfaces.lean`、`no-sorry.lean`、`axioms.lean`，四项均返回 0，输出与冻结记录逐字节一致。仓库的公开接口测试逐项核对了三个根声明的完整类型。123 项公开声明全部通过 `assert_no_sorry`。三个根各自的 `#print axioms` 均只列出 `propext`、`Classical.choice`、`Quot.sound`。

## 2026-12-04 · 三个上游库的公共入口

基线为 PR #3 合入后的 `e8367c7ddc15fb73f74bdcc9293b9f5e4f796b31`。基线严格构建 3197 个作业，测试 3198 个作业，均通过。三库新增六个上游端点和五个匿名测试。第 3.1 定理与第 3.2 推论仍是本地文献定理计数中的两项。[应用测试](../test/LeanGeometryTests.lean) · [冻结声明记录](#huisken-单调公式-31-和-32-已冻结)

| 上游 | 实际使用范围 |
| --- | --- |
| OpenGA | 在紧参数域上先证明二维参数面积有限，再以质量公式得参数化 varifold 的质量有限。自交按参数重数计。 |
| TauCeti | 由诱导度量得到浸入速度平方；由固定端点曲线变分公式计算中心曲线能量的一阶导数。两项均来自正式匹配 tag。 |
| EllipticRegularityLean | 用 Brunn–Minkowski 得到紧集与自身的 Minkowski 和的体积下界。另从命题 1.21 的完整提供者得到零高斯均值紧支光滑函数的加权 L² 能量估计。 |

依赖配置独立提交于 `6abd6f1b920ce0ac0302a31e833beeeea67bd787`。本轮仍用 Lean 4.35.0 和 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。根 manifest 共 13 个 Git 依赖和两个仓内相对路径包 QinCompat、OpenGACompat。TauCeti、Scott 直接导入锁定版本的原模块；OpenGA 的七文件模块补丁在本地构建目录应用。依赖、兼容改动与各声明的文献定位、假设、测试和公理分别记录。[架构与版本](architecture.md) · [知识图](knowledge-map.md) · [来源与验证](upstreams.json)

| 项目验收 | 本轮结果 |
| --- | --- |
| `lake build --wfail` | 正式库通过，3322 个作业。 |
| `lake test --wfail` | 公共入口测试通过，3323 个作业。既有 Qin、Mathlib 和 Huisken 结果随同回归。 |
| 外部 Lake 消费者 | 从根入口运行三库调用及公理断言，通过，3325 个作业。 |
| 公理 | 从根入口对 28 项声明分别运行 `assert_no_sorry` 与 `#print axioms`。三库的六个端点各自只含 `propext`、`Classical.choice`、`Quot.sound`，其他声明的输出也在允许的集合内。 |

可进一步研究二维参数曲面质量与像集 Hausdorff 面积之间的公式。TauCeti 的外在平均曲率与 varifold 第一变分仍待兼容的模块版本和单独验证；Gaussian Poincaré 的固定欧氏测度估计与 Huisken 的移动诱导面积具有不同前提。

## Tosatti 的 KAWA 讲义

[独立子包](../papers/Tosatti-KAWA/)使用 Lean 4.36.0 和 KAWA 命名空间。根库使用 Lean 4.35.0。子包与 [QinBridge 扩展](../papers/Tosatti-KAWA/QinBridge/)有各自的 Lake 入口、依赖锁和测试。

[逐项清单](../papers/Tosatti-KAWA/docs/Checklist.md)覆盖 52 项编号证明性命题，15 项原结论已证，1 项有反例和完整订正，17 项部分完成，19 项尚未完成。引理 2.1 的[存在性、唯一性和连通性条件](../papers/Tosatti-KAWA/QinBridge/KawaQin/Potential.lean)以及[命题 6.4 的两个方向](../papers/Tosatti-KAWA/QinBridge/KawaQin/CalabiYau.lean)均有公开调用测试。单常数唯一性的连通性差异按反例及订正计一次。

[验证报告](../papers/Tosatti-KAWA/docs/Verification.md)列出构建、独立调用和传递公理核查。一般短时存在、独立于终时的局部高阶估计以及流的延拓仍是定理 3.1 的主要缺口。另见[勘误审阅](../papers/Tosatti-KAWA/docs/Errata.md)。

[后续证明](../papers/Tosatti-KAWA/docs/NewResults.md)在不假设丰沛性的前提下，证明了体积增长次数等于典范类的数值维数。猜想 6.3 仍缺与 Kodaira 维数的等式。定理 3.1 在正阶导数界下得到终时正定性，定理 5.2 的收敛部分已归约到正阶中点估计。[扩展库核查](../papers/Tosatti-KAWA/scripts/ExternalReplay/)分开记录了分段内核重放和源码重新编译。
