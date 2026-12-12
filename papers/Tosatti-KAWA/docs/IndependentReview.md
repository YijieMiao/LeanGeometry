# 引理 2.1 与命题 6.4 的独立陈述复核

本次复核核对了上传 PDF 的第 4、78、79 页和 arXiv:1508.04823v5 的 TeX。下列行号均指该版 TeX。上传件和本地公开 PDF 的 SHA-256 均为 `898475fc61323c7632f8c96baed381d611b412154c263f4757c4ea668adbc453`。复核对象为 `KawaQin` 三个候选源码文件，SHA-256 前 16 位分别为 `Potential.lean f42882c066d079f1`、`ComponentTrace.lean 72f12ce47ea07cf1` 和 `CalabiYau.lean 7242b91c28739bc2`。后续改动须按新版本核验。复核者参与过辅助模块 `ComponentPotential`、`VolumeNormalization` 和 `Disconnected` 的实现。

## 输入与结论

下表把两个主陈述的共同输入列一次。A 指 `KAWA.ddbar_lemma_on_components` 与 `KAWA.ddbar_lemma_iff_preconnected` 的外层输入，B 指 `KAWA.IsKahlerRicciFlowOn.bounded_topPower_iff_deRham_firstChern_zero`。花括号表示隐式输入，方括号表示类型类。括号内的展开项只解释相应输入，不另计为绑定变量。

| 适用 | 源码绑定变量 | 分类 | 原文行号与展开 |
|---|---|---|---|
| A、B | `{n : ℕ}` | TYPING | 99–102，复维数，无下界 |
| A、B | `{X : Type*}` | SOURCE | 110、2591，任意紧 Kähler 流形 |
| A、B | `[TopologicalSpace X]` | TYPING | 99，流形拓扑 |
| A、B | `[ChartedSpace (Fin n → ℂ) X]` | TYPING | 99–102，复坐标图 |
| A、B | `[IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]` | TYPING | 99，复解析换图，无边界 |
| A、B | `[T2Space X]` | TYPING | 99，Hausdorff 流形约定 |
| A、B | `[CompactSpace X]` | SOURCE | 110、2591，紧性 |
| A | `{w : ↥(closedForms n X)}` | SOURCE | 99–102、110，见证 Kähler 性的光滑闭实 (1,1) 形式 |
| A | `{a : ↥(closedForms n X)}` | SOURCE | 110，所给 α，恰当性蕴含闭性 |
| A | `(hw : IsKahler w)` | SOURCE | 99–102，每个非零向量 v 上 ω(v,iv)>0 |
| A | `(ha : IsExactForm a)` | SOURCE | 110，存在全局光滑实一形式 β，满足 dβ=α |
| B | `{w₀ : ↥(closedForms n X)}` | SOURCE | 68–75、2591，流的初始形式 |
| B | `{w : ℝ → ↥(closedForms n X)}` | SOURCE | 2591，同一条非负时间路径 |
| B | `(hw : IsKahlerRicciFlowOn w₀ w ⊤)` | SOURCE | 68–75、2591，每个有限半开区间上联合光滑、初值、正定、方程及零时右导数 |
| B | `(h₀ : IsKahler w₀)` | SOURCE | 68–75，初值是 Kähler 度量，也可从流推出 |
| A 的单常数版另加 | `[PreconnectedSpace X]` | EXCESS | 110 未明写，若允许不连通则不能无条件加入 |

按源码外层变量计，A、B 各有 SOURCE 6、TYPING 5、STANDING 0、RULED 0、EXCESS 0。仅 `ddbar_lemma` 在允许不连通的解读下额外有 EXCESS 1。下文给出定义与量词复核。未见把所求势、标量方程可解性、谱估计、交数不等式或体积刚性作为公开输入。

**引理 2.1。** `ClosedForms.lean` 在每个图的开目标上要求实光滑、外微分为零、Hermitian 表示及重叠区拉回相容，图外置零仅固定代表。`PositiveForms.lean` 证明向量测试与矩阵正定等价。`ExactForms.lean` 的全局实原始形式不预设特殊类型。`KAWA.metricMatrix_ddC` 对应复 Hessian，实拉普拉斯等于复拉普拉斯的两倍。恰当形式的迹积分由 Stokes 证明为零。`Potential.lean` 在正维连通分支调用 Qin 的均值零 Poisson 定理，零维单独处理，再沿开闭分支拼接全局光滑实势。

原文先取势 u，再对每个同势方程的 v 取一个常数 c，使全空间 v=u+c。全局常数的结论恰与预连通性等价，空空间也适用。若不预设连通，`Pluriharmonic.lean` 第 218 行用非平凡开闭集指示函数与零函数构造反例。`Disconnected.lean` 第 52 和 119 行进一步给出具体两点零维见证，以及任意非空紧 Kähler 流形的两个副本不交并上的见证，都对零形式否定单常数唯一性。`ddbar_lemma_on_components` 给出任意 X 的存在性与逐分支唯一性。应明确连通约定或列为自行订正，不能把逐分支结论当作无条件单常数结论。

**命题 6.4。** 量词为给定长期解后存在 C>0，对所有 t≥0 同时有界。右侧按第 193、1456、1492 行取实第一陈类为零。`H11` 是闭实 (1,1) 形式模全局 i∂∂̄ 势，`deRhamH2` 是全部闭实二形式模全局实一形式的外微分。`firstChernClass` 是 Ricci 类除以 2π，已证与初始度量选择无关。`h11ToDeRham_injective` 由 2.1 的存在性推出，未假定有限维、半丰沛、典范丛全纯平凡或曲率为零。`ComponentTrace.lean` 先逐分支减去均值再求解并拼接。体积多项式、迹非负和严格变分给出刚性，覆盖零维、一维与不连通情形。这条证明没有形式化讲义证明所引的全部 Hodge–Riemann 理论。

第 2582、2600 行采用 ∫ωⁿ。`kahlerMetricVolume` 是黎曼体积，`topPowerIntegral_eq_volume` 给出相差的正因子 n!。`bounded_topPower_iff_bounded_volume` 已证明两种一致上界可分别用 C/n! 和 n!C 转换，此次复核的 `CalabiYau.lean` 已串接实上同调版本，结论与讲义规范一致。

## 机器验证边界

复核时 Qin 版本为 `260d78bde1734eea2c25ed8b015c254d680f481f`。复核者已单线程运行 `VolumeNormalization.lean` 和 `Disconnected.lean` 的警告视为错误编译，并在当前入口上内联源码运行完整类型调用、`assert_no_sorry` 与 `#print axioms`，仅见三个标准公理。三份候选源码在本次复核时仍等待 Poisson 依赖，以上意见只覆盖陈述、定义与证明路线。最终公共入口的独立调用、传递公理、构建和测试应以整合后的实际日志为准。本次未见独立的作者冻结声明清单，故本记录不构成冻结版本的签核。

## 整合后复核

整合时再次对照第 4 页和第 78–79 页，复查了最终版本的绑定变量、矩阵与体积约定、Poisson 方程的零均值来源和连通性。相对上面的候选稿，`Potential` 调整了标题和局部实例语法，`CalabiYau` 显式使用减去势后与原类相等的证明，`ComponentTrace` 保持原样。三个文件最终 SHA-256 前 16 位依次为 `346347d4528a46e3`、`2b371417071d91f0`、`72f12ce47ea07cf1`。

[势方程](../QinBridge/checks/PoissonPublic.txt)、[常迹代表](../QinBridge/checks/ComponentTrace.txt)、[不连通反例](../QinBridge/checks/Disconnected.txt)和[体积有界判据](../QinBridge/checks/CalabiYau.txt)已分别在独立 Lean 进程中从 `import KawaQin` 调用并通过。两个版本的 6.4 分别比较黎曼体积和顶次幂积分，量词中的 C 均在 t 之前选取。核验记录见[验证报告](Verification.md)。
