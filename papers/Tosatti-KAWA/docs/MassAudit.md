# 第 5 节极限质量的陈述核对

核对 [KAWA 讲义](https://arxiv.org/abs/1508.04823v5) 第 38–42 页，尤其是第 39 页选择屏障和第 42 页两个质量极限的段落。另核对 [Collins–Tosatti 定理 1.1](https://arxiv.org/abs/1304.5216) 的条件与结论。

## 量词和规范

- `IsNormalizedFlow` 在每个有限时间窗要求联合光滑、正定、初值与流方程，包含零时右导数。`normalized_iff_potential` 给出标量方程及反向推导。所有大时间结论均只用正时刻的通常导数。
- `kahlerVolume` 的局部系数是 n! 乘 Hermitian 行列式。`positiveVolumeMeasure` 用同样的规范，已证参考度量无关，并且 ωⁿ 对应 n! 倍实黎曼测度。`topPowerIntegral` 处理任意实闭 (1,1) 代表，通过同调不变性及 `normalized_flow_class` 识别极限。负号和 2π 属于极限类，取 n 次幂在后。
- `negative_class_limit_mass` 在所有初始度量和所有给定解之前固定 χ、Ω、L。上下速度界推出时间导数一致趋零及指数密度一致收敛。`normalized_topPowerIntegral_tendsto` 对一般归一化流成立，极限类无需正定。

## 一般质量步骤

`normalized_exponential_mass` 从标量方程推出全空间逐点极限 U = lim exp φ ≥ 0。令 F = ∫ exp φ Ω，G = ∫ ω(t)ⁿ。对 F 积分号下求导，指数凸性及速度上界给出 F + F′ ≤ G ≤ exp(C(1+t)exp(−t)) F。控制收敛给出 F 的极限，实数中值定理给出 F′ 趋于零的时间序列，故两种积分极限相等。无需预设速度或度量收敛。

`normalized_limit_mass_with_barrier` 使用第 39 页给定的屏障。L¹ 条件按一个光滑正体积测度下的可积实值代表及几乎处处相等表达。正体积测度之间绝对连续，故极点集对任意光滑正体积测度为零测集。L 在极点集延为零，exp L 在其上等于 1，只要求 exp L 与 U 几乎处处相等。严格正质量等价于 X 非空。讲义 5.3 的正自交情形排除了空流形。

## 负类的后续张量结论

`negative_class_barrier` 取正背景 χ 和恒零屏障，给出无极点、L¹ 代表、非空时上确界零及逐图统一 Hessian 比较。一般屏障存在问题在这一情形不再需要。

`negative_rescaled_weak_trace_limit` 对原文的 ω(t)/t、任一固定 Kähler 参考度量和光滑测试函数给出迹配对的公共极限。用 Green 第二恒等式将势上的复拉普拉斯移到测试函数上，体积规范中的因子 2 在两侧抵消。`negative_normalized_tensor_cluster` 及 `negative_rescaled_tensor_cluster` 只要求逐点子列极限为光滑闭实 (1,1) 形式。已证度量下界给出正性，速度趋零确定光滑对数密度。对所有参考度量的迹配对分别取极限，再由迹刚性确定张量，推出 Ric(b) = −b。

`negative_rescaled_convergence_of_subsequences` 的附加条件是任意趋向无穷的时间序列都有空间局部光滑收敛到某一光滑闭实 (1,1) 形式的子列。该条件未要求极限正定、相同或满足 Einstein 方程，三项结论都由证明推出。

## 局部导数界与光滑收敛

`closedForms_limit_of_local_bounds` 在任一超滤子上抽取各阶局部极限并证明所得张量的换图相容性、光滑性、Hermitian 对称性和闭性。`closedForms_smooth_subsequence` 对紧流形给出同一严格递增子列，沿它在所有图所有紧子集上各阶导数一致收敛。先通过有限图覆盖抽取零阶收敛，再用逐点极限的唯一性统一各阶极限。仅要求对每个图、每个导数阶数及图像内的每个紧集存在最终成立的界，常数和开始时间均可依赖这三项。

`negative_normalized_smooth_limit_of_bounds` 证明归一化流在上述界下收敛为唯一负 Kähler–Einstein 度量。`negative_rescaled_convergence_iff_bounds` 和 `negative_rescaled_convergence_iff_rescaled_bounds` 在给定负类长时间解后，将原文 ω(t)/t 的全流光滑收敛及极限唯一性分别化归于归一化流和直接重标度流的各阶局部界。这些判据中没有候选极限或子列紧性假设。

## 仍须保留的边界

- 可以记录 U5.limitMass 在给定流和第 39 页屏障条件下的完整积分推导。未证明仅由 nef 且正自交构造该屏障，也未在此识别极点集为几何定义的 Null。Collins–Tosatti 定理 1.1 识别非 Kähler 轨迹与 Null，另需正闭流及其解析奇性构造。4.9 和 U5.barrier 的一般情形仍待证明。
- 尚未从初始数据证明长期流存在。尚须从流方程证明度量的高阶局部估计，才能应用上述紧性结论。一般奇异情形的正则集上仍须证明光滑收敛及 Einstein 方程。不能据此将 5.2、5.3、U5.localEstimates 或 U5.localKE 整项标为已证。
- 同一极限类的质量相等不能单独推出势或张量相等。不同初始度量的极限识别需另外使用比较原理等论证。

## 局部验证

`NegativeMass`、`GeneralMass` 的 8 项和 4 项公开结果均通过完整类型的独立调用。临时独立模块分别对 19 个和 15 个常量执行了 `assert_no_sorry`、`#print axioms` 和传递公理白名单检查，均通过，独立内核重放返回 0。`JetCompactness`、`ClosedFormCompactness` 和 `FlowCompactness` 共 8 项公开结果通过独立调用，分别检查了 12、8、8 个常量，三个模块内核重放均返回 0。正式包的构建与审计应以其自身日志为准。
