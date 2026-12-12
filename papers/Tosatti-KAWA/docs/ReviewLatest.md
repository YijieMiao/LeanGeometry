# 混合交数与长期收敛的独立陈述复核

**候选稿的审阅结论**  第 79 页所需的两个消失结论已有任意 nef 类的证明，使用了与讲义不同的论证。审阅时建议补做典范类代表和两个槽位的独立入口测试。定理 5.2 的结论在给定长期流的前提下已被归约为归一化流的局部各阶空间导数界。该归约没有给出这些导数界，5.2 仍应列为部分完成。

## 版本和证据范围

以 [讲义 v5](https://arxiv.org/pdf/1508.04823v5) 为准。正文行号均指 TeX，SHA-256 为 `2bdfec5bc8d306f1e19c666135e7783dcdd17647f896cacb584084194d631e7c`。核对了第 38、41 和 79 页的相关陈述，并回查第 4、5、23 页的定义和高阶估计。以下是本次审阅的源码快照。

| 文件 | SHA-256 | 核对对象 |
|---|---|---|
| [Intersections.lean](../QinBridge/KawaQin/Intersections.lean) | `eeb373543ba17dd71277d4f1cb3474d627a653e349d29b039b76405f0d515ef2` | 26、76、97、107、112、119、144 行 |
| [JetCompactness.lean](../LeanWorkspace/KAWA/JetCompactness.lean) | `dee59b4efce32ae68b3a562576819e72a840b94d2e4a2ffab8d6190aa1251180` | 93、208 行 |
| `FlowCompactness.lean` 候选稿 | `44f5a8dcfbd75e547a299a46d64993c5ce6d17877d1c89361ce61b550e642855` | 45、93、130 行，当时第 3 行导入临时模块 |

此次按 `lean-statement-audit` 复核数学陈述和证明中的实际调用，没有运行 Lean。审阅时未见这些新声明的逐声明冻结清单。本文不签发冻结版本、通过编译、公理闭包或公共入口验证的证明。后续改动应按新文件重新辨认并核验。

## 输入和量词

下表按外层变量逐项核对。A 为 `KAWA.nef_mixed_vanishing`，目标是第 79 页的推理步骤。B 为 `KAWA.negative_normalized_smooth_limit_of_bounds`，C 为 `KAWA.negative_rescaled_convergence_iff_bounds`。B、C 都以第 5 节给定长期解的语境为准。花括号表示隐式输入，方括号表示实例。

| 范围 | 绑定变量 | 分类 | 原文定位和内容 |
|---|---|---|---|
| A、B、C | `{n : ℕ}` | TYPING | 99，复维数 |
| A、B、C | `{X : Type*}` | SOURCE | 99、1233、2591，流形本身 |
| A、B、C | `[TopologicalSpace X]` | TYPING | 99，底空间拓扑 |
| A、B、C | `[ChartedSpace (Fin n → ℂ) X]` | TYPING | 99–102，局部复坐标 |
| A、B、C | `[IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]` | TYPING | 99–102，复解析换图 |
| A、B、C | `[T2Space X]` | TYPING | 99，Hausdorff 流形约定 |
| A、B、C | `[CompactSpace X]` | SOURCE | 99、1233、2591，紧性 |
| A | `{w : ↥(closedForms n X)}` | SOURCE | 2591、2602，固定背景形式 |
| A | `{a : ↥(closedForms n X)}` | SOURCE | 104–106、2602–2605，任意代表，推广了标准类的情形 |
| A | `(hn : 0 < n)` | SOURCE | 2602，首个混合积分仅用于正维数。取二次项时须另用 n ≥ 2 |
| A | `(hw : IsKahler w)` | SOURCE | 99–102、2591，正定性 |
| A | `(ha : IsNef n X (classOf n X a))` | SOURCE | 128、2603，类 nef |
| A | `(hz : firstMixedIntegral hn hw a = 0)` | SOURCE | 2602，该子步骤从首个混合积分为零出发 |
| B、C | `{w₀ : ↥(closedForms n X)}` | SOURCE | 1233，初始形式 |
| B、C | `{w : ℝ → ↥(closedForms n X)}` | SOURCE | 1233、1259–1269，B 为归一化流，C 为原流 |
| B、C | `(h₀ : IsKahler w₀)` | SOURCE | 1233，初始度量正定 |
| B、C | `(hneg : -firstChernClass w₀ h₀ ∈ kahlerCone n X)` | SOURCE | 116–117、193、1245–1247，开锥条件 |
| B | `(hw : IsNormalizedFlow w₀ w)` | SOURCE | 1233、1259–1269，按讲义等价归一化 |
| C | `(hw : IsKahlerRicciFlowOn w₀ w ⊤)` | SOURCE | 71–78、1233，在全部非负时间给定同一解 |
| B | `(hb : ∀ e m K, …)` | EXCESS | 1371–1373 是证明中需要导出的高阶估计，未列入 1245–1247 的前提 |

| 目标 | SOURCE | STANDING | TYPING | RULED | EXCESS |
|---|---:|---:|---:|---:|---:|
| A | 8 | 0 | 5 | 0 | 0 |
| B 对照 5.2 | 7 | 0 | 5 | 0 | 1 |
| C 对照 5.2 | 7 | 0 | 5 | 0 | 0 |

下表继续拆开 B、C 的 `hw`。替换表中该行后，B、C 各有 SOURCE 10，其余分类不变。C 的等价式右侧仍需独立证明，外部输入没有 EXCESS 不足以推出左侧。

| 展开项 | 分类 | 原文 |
|---|---|---|
| 每个有限初始半开区间的联合光滑性，以局部时空光滑延拓表示 | SOURCE | 71–78、1233、1259–1269 |
| 同一条路径满足 `w 0 = w₀` | SOURCE | 71–78、1233、1259–1269 |
| 区间内每个时刻的 Kähler 正定性 | SOURCE | 99–102、1233 |
| 每个坐标点的区间内导数等于 −Ric，归一化后另减 w，零时为右导数 | SOURCE | 71–78、1259–1269 |

`closedForms` 要求每个图上实光滑、外微分为零、Hermitian 表达和重叠区拉回相容。图外零值只固定代表。正性在非零向量 v 上检验 ω(v,iv)>0。实 (1,1) 类按 104–106 行对全局实光滑势的 i∂∂̄ 取商。开锥是正代表之像。nef 取模拓扑下闭包，[Nef.lean](../LeanWorkspace/KAWA/Nef.lean#L48) 已将其等价到每个 ε>0 另取势的原文条件。没有默认任意 nef 类有光滑半正代表。第一陈类是 Ricci 类除以 2π，标准类取其负号。三个目标均无连通性假设。

## U6.primitive 的精确范围

[第 79 页](https://arxiv.org/pdf/1508.04823v5#page=79) 第 2602–2608 行从首个混合积分为零及 nef 性推出二次混合积分与该类均为零。原证明依次使用 Khovanskii–Teissier 和 Hodge–Riemann 关系。A 先由 [NefRigidity.lean](../QinBridge/KawaQin/NefRigidity.lean#L44) 得到类为零，再由顶次积分的上同调不变性与多项式系数唯一性推出每个正次数的混合积分为零。前一步逐连通分支求常迹代表，再使用迹的非负性和原始形式的负性。未把后一步的消失作为前一步的假设。这个论证覆盖不连通情形，也没有把全空间的一个积分为零直接等同于逐分支原始性。

- `mixedPowerIntegral hw a S` 的第 i 个槽位在 i∈S 时取 a，其他槽位取 w。若 r=|S|，它就是 ∫ wⁿ⁻ʳ∧aʳ。两置换的符号和来自 [VolumeWedge.lean](../LeanWorkspace/KAWA/VolumeWedge.lean#L24)，转置对应反全纯行指标。全取 w 时系数是 n! det G，以实度量体积积分时只除以 det G。另见 [Mixed.lean](../QinBridge/KawaQin/Mixed.lean#L47) 的首个混合项 n!∫ tr_w(a)/n。二项式系数只用于从多项式中提取单个槽位选择的贡献。
- `mixedDetRatio` 是任意矩阵上的算术辅助函数。Lean 对零分母的除法全定义，故不能直接称它是任意矩阵上的几何体积比。实际积分只使用正定 G，且不要求 A 可逆。`mixedDetRatio_interpolation` 的右侧与图无关。`continuous_mixedDetRatio` 给出连续性，紧性与有限体积保证可积。`mixedPowerIntegral_card` 处理同基数槽位选择，没有在这里建立一般混合上同调环。
- 对 n≥2，取两个不同槽位得到讲义的二次项。n=1 时只能取一次项，A 已给类为零。n=0 不适用 A。审阅时的入口测试已写给定 |S|=2 的调用，尚可加入标准类代表、从 n≥2 构造 S 的消费测试。长期流可用 [nef_of_immortal](../LeanWorkspace/KAWA/FlowClass.lean#L160) 与 [firstMixed_zero_of_bounded_volume](../QinBridge/KawaQin/Mixed.lean#L64) 供应两项数学前提。若进一步声称整个命题 6.4 的证明，不能把 `hz` 当作命题输入。
- 该子步骤的推论与两条一般外部理论应分开登记。A 没有证明一般的 Khovanskii–Teissier 不等式，也没有定义并证明全部原始类上的 Hodge–Riemann 正定性。

## 5.2 的紧性步骤和确切缺口

[第 38 页](https://arxiv.org/pdf/1508.04823v5#page=38) 第 1233 行固定极大解，接着假定 T=∞。在此语境下可给定长期流。若另要求由任意初始度量和负第一陈类构造长期流，还需定理 3.1 或推论 3.2 的存在性方向。

1. `smooth_limit_of_local_bounds` 取有限维实赋范源、靶空间，开集 s，实时间上的超滤子 u，以及每个时刻空间光滑的族。对每个 m 和紧子集 K 先选 C，再要求沿 u 最终对 K 中所有点统一有界。第 m+1 阶给等度连续性，局部一致收敛与求导定理识别各阶极限。该引理本身没有指定 u 趋向正无穷，也没有推出时间偏导收敛。
2. `closedForms_limit_of_local_bounds` 在所有图上使用同一个 u。零阶极限保留 Hermitian 性和换图关系，一阶极限保留闭性。所得极限是全局光滑闭实 (1,1) 形式，单凭这个紧性步骤不能保证正定。
3. `exists_pointwise_sequence_of_chart_limit` 使用 u 细于时间尾滤子、紧性及零阶局部一致收敛，从有限覆盖得到同一条趋于无穷的时间序列，再换图推出每点张量收敛。它不要求序列严格递增，也不声称此序列在所有阶同时收敛。
4. B 用 [negative_normalized_tensor_cluster](../QinBridge/KawaQin/TensorLimit.lean#L257) 证明这个闭形式正定且满足 Ric(b)=−b，随后用所有负 Einstein 度量的唯一性识别每个超滤子极限，得到整个时间尾的收敛。C 用 [rescaled_limit_iff](../LeanWorkspace/KAWA/RescaledLimit.lean#L90) 恢复原文的 w(s)/s。时间零点的除法取值不影响正无穷的极限。`SmoothLimitOn ⊤` 在每个图、每个空间阶数及每个紧坐标子集上要求一致收敛，含零阶，不限于逐点或子列。唯一性对所有满足该方程的 Kähler 度量量化。
5. C 的右侧为每个图 e、每个 m≥0、每个紧 K⊂e.target 存在 C 和时间阈值，之后对所有 t 和 z∈K 有 ‖Dᵐw_normalized(t,z)‖≤C。常数和阈值都可依赖这三个参数。C 以双向证明识别剩余任务，不能以 C 自身供应右侧。负类已有的双边零阶度量估计不足以单独给出任意 m。该归约也没有覆盖 5.3 仅 nef 且大的退化情形。

### 从 3.11 过渡到 5.2 的数学核查

[第 41 页](https://arxiv.org/pdf/1508.04823v5#page=41) 第 1371–1373 行使用高阶估计。[第 23 页](https://arxiv.org/pdf/1508.04823v5#page=23) 第 739–750 行的 3.11 写的是未归一化方程。可以对每个 s≥0 取

$$
v_s(σ)=(1+s)^{-1}w(s+(1+s)σ)
      =(1+σ)w_{\rm normalized}(\log((1+s)(1+σ))),\quad 0≤σ<1.
$$

因 Ricci 形式在正的常数倍下不变，v_s 解未归一化方程。归一化流的固定双边界给出与 s 无关的双边界。应使用 3.11 后半条，固定 ε=1/2，使常数独立于变化的初值 v_s(0)。对每个 t≥log(3/2)，取 s=(2/3)exp(t)−1 得 v_s(1/2)=(3/2)w_normalized(t)。仍须证明所用的内部高阶估计，并在固定紧坐标块上比较背景协变导数界与坐标导数界，或直接证明对应坐标版估计。这段是数学推导，本次未对它运行 Lean。


## 合入后的核对

原候选稿中的有限图抽取已移至 [ClosedFormCompactness](../LeanWorkspace/KAWA/ClosedFormCompactness.lean)。[FlowCompactness](../QinBridge/KawaQin/FlowCompactness.lean) 的合入版本 SHA-256 为 `9a1f00eb3e4840da61329e5a5c3b93b02d076bd2f980e4f8b62a4199e9f3876c`。最终接口分别在 [FlowCompactness 测试](../QinBridge/checks/FlowCompactness.txt)和 [Growth 测试](../QinBridge/checks/Growth.txt)调用。后者从实际流、体积上界、典范类代表及维数条件选出两个槽位。上述时间重标度推导现已在 [TimeSlab](../QinBridge/KawaQin/TimeSlab.lean) 和 [Midpoint](../QinBridge/KawaQin/Midpoint.lean) 中完成。正阶内部估计仍未证明。另见[正式版的适用条件](NewResults.md)与[验证结果](Verification.md)。
