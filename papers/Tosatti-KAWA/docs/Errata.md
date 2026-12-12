# KAWA 讲义的错误、证明缺口与订正建议

依据[讲义 PDF](https://arxiv.org/pdf/1508.04823v5)和[同版 TeX](https://arxiv.org/src/1508.04823v5)。以下页码指讲义印刷页，行号指 TeX 源文件。下文用 $dd^c=i\partial\bar\partial$，纤维复维数 $d=n-m$。涉及多个版本的命题时，分别说明原文、反例和建议订正的范围。纸面证明、局部代数结论和整条几何命题的 Lean 证明分别记载。

## 一、作者勘误的核实状态

**现有资料未能确认作者是否针对下列事项正式发布过勘误。** 同一讲义中出现的正确公式可用于辨认笔误，但不能替代作者确认。下文所有改写、反例和补证均属本项目的数学审阅。已核对的文献包含 [81] 的[公开预印本](https://arxiv.org/pdf/1302.6545#page=42)，其引理 9.1 也有下述问题。此处没有据此判断其他版本是否已修订，也没有把任何开放问题的建议改写列为已解决。

## 二、原文错误及反例

### 1. 第 4 节多乘了一次 $2\pi$

[第 7 页，第 193 行](https://arxiv.org/pdf/1508.04823v5#page=7)给出 $[\operatorname{Ric}(\omega)]=2\pi c_1(X)$。[第 26 页，第 863–865 行](https://arxiv.org/pdf/1508.04823v5#page=26)和[第 28 页，定理 4.5，第 921–925 行](https://arxiv.org/pdf/1508.04823v5#page=28)的极限类均正确。发生冲突的四处是[第 27 页，第 884 行](https://arxiv.org/pdf/1508.04823v5#page=27)的积分、[第 27 页，定理 4.3，第 902 行](https://arxiv.org/pdf/1508.04823v5#page=27)、[第 28 页，第 928–930 行](https://arxiv.org/pdf/1508.04823v5#page=28)的背景形式，以及[第 30 页，第 1002 行](https://arxiv.org/pdf/1508.04823v5#page=30)的证明。四处都在 Ricci 形式前写了 $2\pi T$。

令 $w=[\omega_0]$、$r=[\operatorname{Ric}(\omega_0)]$。设 $T$ 是射线 $w-tr$ 留在开凸锥中的正有限最大时间。则 $w-Tr$ 在边界，而 $w-2\pi Tr$ 在闭包外。否则，从内点 $w$ 连到后者的线段在参数 $1/(2\pi)$ 处仍在锥内，与终时性矛盾。因此原式甚至不满足第 9 页定义零轨迹所要求的 nef 条件。第 930 行要求的 $\operatorname{Ric}(\Omega)=-\chi$ 也会产生 $r=2\pi r$ 的矛盾，因有限终时排除 $r=0$。

**具体反例。** 取[例 3.12，第 23–24 页，第 778–788 行](https://arxiv.org/pdf/1508.04823v5#page=23)中的 $\mathbb{CP}^1$。令 $\omega_0=\omega_{\rm FS}$，则 $\omega(t)=(1-2t)\omega_0$，$T=1/2$。常数缩放不改变 Ricci 形式，故这是精确解。极限积分是零，错式却给 $(1-2\pi)\int_X\omega_0<0$。若还要反驳第 884 行的**严格正性判据**，取[例 3.15，第 24–25 页](https://arxiv.org/pdf/1508.04823v5#page=24)的两个相同球面的积。仍有相同缩放解和终时，实际体积趋零，但错式顶次积分为 $(1-2\pi)^2\int_X\omega_0^2>0$。

**订正。** 采用[第 33 页，第 1110 行](https://arxiv.org/pdf/1508.04823v5#page=33)的 $\alpha=\omega_0-T\operatorname{Ric}(\omega_0)$。于是 $[\alpha]=w-2\pi T c_1(X)$，背景插值的类为 $w-tr$，可取 $\Omega=\omega_0^n$。这一订正只消除归一化矛盾，未证明定理 4.3 的局部光滑收敛。

**Lean 范围。** [ricci_normalization](../LeanWorkspace/KAWA/RicciNormalization.lean#L50)、[ricci_interpolation](../LeanWorkspace/KAWA/RicciNormalization.lean#L74) 和[实半轴见证](../LeanWorkspace/KAWA/RicciNormalization.lean#L94)验证了一般开凸锥论证、插值和实例。在 [FiniteBackground](../LeanWorkspace/KAWA/FiniteBackground.lean) 中，已证明对实际紧 Kähler 流形，只要上同调时间有限，初始 Ricci 类就不为零，对每个正 T 原印体积形式均不存在。证明使用任意正体积形式的 Ricci 类等于初始 Ricci 类，故原印要求必将该非零类乘以 $2\pi$ 后保持不变。[订正形式](../LeanWorkspace/KAWA/FiniteBackground.lean) 不需要终点正性，给出实际 $\Omega=\omega_0^n$、背景线性插值和已有流的逐时类等式。[测试](../checks/FiniteBackground.txt)保留了两种系数。具体射影空间解、积分及从流最大时间到锥射线时间的几何等式仍未完成。未将该条计为已证的完整几何反例及订正。

### 2. 猜想 4.19 的极限端点

[第 37 页，第 1210–1223 行](https://arxiv.org/pdf/1508.04823v5#page=37)写 $t\to0$。上面的球面解满足 $[\omega_0]=\pi c_1(X)$，但其直径为 $\sqrt{1-2t}\operatorname{diam}(X,\omega_0)$，在零时趋于正数。第 1223 行所述上界与有限时灭绝相符的端点是 $t\uparrow T$。改写后仍应作为猜想处理。**Lean 范围**为未完成，不能用一个缩放特例证明一般等价。

### 3. 定理 5.23 在连通纤维的积丛上也不成立

[第 72–73 页，第 2395–2440 行](https://arxiv.org/pdf/1508.04823v5#page=72)断言，闭黎曼流形间的光滑纤维丛 $\pi:M\to B$ 上，只要 $g_t\to\pi^*g_B$ 于固定背景 $C^0$ 范数，就有 $(M,g_t)\to(B,g_B)$ 的 Gromov–Hausdorff 收敛。下述例子满足原文全部假设。

取 $S=\mathbb R/\mathbb Z$，$M=S\times S$，$B=S$，$\pi(x,y)=x$。背景度量分别为 $dx^2+dy^2$ 和 $dx^2$。坐标微分在整数平移下不变，故在商上良定义。对每个 $t\ge0$ 设 $a=(1+t)^{-1}$，令

$$
g_t=(dx+a\,dy)^2+a^4dy^2,\qquad
[g_t]=\begin{pmatrix}1&a\\a&a^2+a^4\end{pmatrix}.
$$

第一顺序主子式为 $1$，行列式为 $a^4>0$。这是固定闭光滑流形上随时间光滑的平坦黎曼度量。张量差的背景范数平方恒为 $2a^2+(a^2+a^4)^2$，故满足所要求的一致收敛。

取任意两点和任意提升，写提升差为 $(x,y)$。取整数 $k,\ell$ 依次满足

$$
|x+k|\le\tfrac12,\qquad |(x+k)/a+y+\ell|\le\tfrac12 .
$$

因此 $|x+k+a(y+\ell)|\le a/2$，且 $|a(y+\ell)|\le(1+a)/2\le1$。从第一点的提升出发，沿向量 $(x+k,y+\ell)$ 走直线段，投影后连接原两点。曲线长度平方至多 $a^2/4+a^2\le 2a^2$。这个上界与端点无关，故 $\operatorname{diam}(M,g_t)\le\sqrt{2}a\to0$。

与一点的两张近似映射可分别取常映射和任选一个点，故实际极限是一点。若原结论成立，对 $\varepsilon=1/4$，[第 10 页式 (2.6)](https://arxiv.org/pdf/1508.04823v5#page=10)要求圆上相距 $1/2$ 的两点经反向映射后的距离至少 $1/4$。这与直径趋零矛盾，因而排除了**所有**近似映射。

**证明失效处。** [式 (5.67)，第 2430–2435 行](https://arxiv.org/pdf/1508.04823v5#page=73)取决于 $t$ 的最短路。张量 $C^0$ 误差给出的长度误差含有背景长度因子。这里投影端点可相距半周期而全空间距离趋零，故所需的一致加性误差不存在。另有两点需要独立处理。式 (5.64) 及第 2418–2420 行使用了纤维内连路，原假设没有保证纤维连通。式 (5.65) 需要一个对所有端点有效的时间阈值。引文 [81] 的[第 42–43 页引理 9.1](https://arxiv.org/pdf/1302.6545#page=42)有相同假设，[式 (9.5) 的论证](https://arxiv.org/pdf/1302.6545#page=43)也使用了同一长度推断。引用这条引理无法补足此步。

**Lean 范围。** [TorusWinding](../LeanWorkspace/KAWA/TorusWinding.lean#L27)证明正性、单位球上一致误差及整数绕行。[FlatTorus](../LeanWorkspace/KAWA/FlatTorus.lean#L111)构造紧度量商并证明直径控制、向一点收敛及不向圆收敛。[FlatGeometry](../LeanWorkspace/KAWA/FlatGeometry.lean#L52)证明局部等距公式和最短段。[flat_quotient_counterexample](../LeanWorkspace/KAWA/LengthComparison.lean#L88)合并主要结论。仍需在 Lean 中构造固定光滑丛、证明度量下降与黎曼距离等于商距离，并否定完整几何量词式。见独立复核。

### 4. 猜想 6.2 和 6.3 把大时间估计延伸到了零时

* [第 77–78 页，第 2558–2565 行](https://arxiv.org/pdf/1508.04823v5#page=77)。$\omega(t)/t$ 在 $t=0$ 没有定义。即使只取 $t>0$，[例 3.13，第 24 页](https://arxiv.org/pdf/1508.04823v5#page=24)的平坦椭圆曲线上有静态长期解，缩放后直径为 $t^{-1/2}D$，$D>0$，不存在统一上界。**Lean 范围**为未完成。
* [第 78 页，式 (6.1)，第 2571–2587 行](https://arxiv.org/pdf/1508.04823v5#page=78)。$\kappa>0$ 时 $V(0)>0$ 已与上界 $Ct^\kappa$ 矛盾。具体取[例 3.14，第 24 页](https://arxiv.org/pdf/1508.04823v5#page=24)的亏格 $g\ge2$ 曲线。由 Riemann–Roch，$\ell\ge2$ 时 $h^0(K^\ell)=(2\ell-1)(g-1)$，故 $\kappa=1$。因 $\operatorname{Ric}(\omega_{\rm hyp})=-2\omega_{\rm hyp}$，$\omega(t)=(1+2t)\omega_{\rm hyp}$ 是长期解，$V(t)/t$ 在 $t\downarrow0$ 也无界。
* **订正。** 两者均可改为 $t\ge1$，或在所有 $t\ge0$ 将缩放和增长式中的 $t$ 换成 $1+t$。后两种写法的大时间部分由 $t\le1+t\le2t$ 互推，小时间部分用紧区间上度量光滑正定。讲义第 2582–2586 行的渐近论证只支持大时间解释。此处未解决一般丰沛猜想。
* **Lean 范围。** [not_upper_bound_at_zero](../LeanWorkspace/KAWA/VolumeGrowth.lean#L79)否定任意零时正值函数的该上界。[two_sided_growth](../LeanWorkspace/KAWA/VolumeGrowth.lean#L129)给出系数非负且常数项与最高次项为正的任意多项式在两种订正下的双边界。[first_mixed_eq_zero](../LeanWorkspace/KAWA/VolumeGrowth.lean#L51)处理命题 6.4 的有界多项式推论。后续已证明[实际流的体积多项式及其全部混合交数系数](../QinBridge/KawaQin/Growth.lean)，[正指数的零时矛盾与首项余项](../QinBridge/KawaQin/CanonicalGrowth.lean)，还有[两种订正下的数值维数判据](../QinBridge/KawaQin/NumericalDimension.lean)。这些是自行订正与数学推论。具体曲线的 Kodaira 维数、几何反例的构造及一般丰沛性尚未在 Lean 中给出，详见[审阅范围](NewResults.md)。

## 三、证明漏洞与公式笔误

### 1. 引理 5.13 中的幂次

[第 59 页，第 1954–1966 行](https://arxiv.org/pdf/1508.04823v5#page=59)。第 1958 行分母的 $n-n$ 应为 $n-m$，才能在纤维上比较同次数的顶次形式。令 $\beta=f^*\omega_Y$，其相对 $\omega$ 的非负特征值为 $\lambda_1,\ldots,\lambda_m,0,\ldots,0$。在酉标架中展开楔积即得

$$
\frac{\omega^{n-m}\wedge\beta^m}{\omega^n}
=\binom nm^{-1}\prod_{i=1}^m\lambda_i
\le \binom nm^{-1}\left(\frac{\sum_i\lambda_i}{m}\right)^m
\le \left(\frac{\operatorname{tr}_\omega\beta}{n}\right)^m.
$$

末步用 $\binom nm=\prod_{j=0}^{m-1}(n-j)/(m-j)\ge(n/m)^m$。原印第 1964 行右边指数为 $n-m$。取 $n=3,m=1$，相对谱 $(1,0,0)$，便要求 $1/3\le1/9$。第 1960 行相应改用 $m$ 即可利用已有迹上界。反例针对中间不等式，未否定势的振幅估计。

**Lean 范围。** [WedgeSpectrum](../LeanWorkspace/KAWA/WedgeSpectrum.lean#L38)和[WedgeEstimate](../LeanWorkspace/KAWA/WedgeEstimate.lean#L57)包含归一化对称多项式层面的反例与一般订正证明。楔积到谱的识别、纤维方程及统一的势估计仍需形式化。

### 2. 定理 5.17 中的垂直迹

[第 62 页，式 (5.46)](https://arxiv.org/pdf/1508.04823v5#page=62)的证明位于[第 71 页，第 2366–2388 行](https://arxiv.org/pdf/1508.04823v5#page=71)。在固定积坐标写 $G=\begin{pmatrix}A&B\\B^*&D\end{pmatrix}>0$，把 $e^{-t}\omega_{\rm SRF}|_{X_y}$ 的正定矩阵 $E$ 延拓为 $\operatorname{diag}(0,E)$。第 2375 行忽略了混合块。分块求逆给出

$$
\operatorname{tr}\bigl(G^{-1}\operatorname{diag}(0,E)\bigr)
=\operatorname{tr}(D^{-1}E)
+\operatorname{tr}\!\left(D^{-1}B^*(A-BD^{-1}B^*)^{-1}BD^{-1}E\right).
$$

第二项是 $\|(A-BD^{-1}B^*)^{-1/2}BD^{-1}E^{1/2}\|_{\rm HS}^2$，当且仅当 $B=0$ 才消失。取 $\rho=e^{-t/2}$，$A=2,B=\rho,D=E=\rho^2$，全空间迹为 $2$，纤维迹为 $1$。这族矩阵与 $\operatorname{diag}(1,\rho^2)$ 一致等价，行列式为 $\rho^2$，基底方向迹也恰为 $1$，故这些点态数据不足以修复证明。

第 2385–2387 行还漏用了外面的 $e^{-t}$。固定积坐标下，背景系数有界时，非垂直块的误差应估成 $Ce^{-t}(1+e^{t/2})=O(e^{-t/2})$。这一步并不能去掉上式的非负项。若另证缩放后混合块 $e^{t/2}B=O(e^{-\delta t})$，由一致等价可使该项为 $O(e^{-2\delta t})$。这只是充分条件，尚需在实际流中证明。选择随 $t$ 变化的正交分裂也必须重新控制坐标系数。

**Lean 范围。** [vertical_trace_add](../LeanWorkspace/KAWA/VerticalBlock.lean#L64)、[vertical_trace_comparison](../LeanWorkspace/KAWA/VerticalBlock.lean#L91)及[scaled_vertical_trace_counterexample](../LeanWorkspace/KAWA/VerticalFamily.lean#L125)验证分块公式、等号条件及反例。没有证明这族矩阵来自满足全局流方程的度量，也未否定或证明定理 5.17 本身。

### 3. 定理 5.22 的纤维维数

[第 68–70 页，第 2299–2359 行](https://arxiv.org/pdf/1508.04823v5#page=68)。第 2355 行写 $\operatorname{tr}A\le n+Ce^{-\eta t}$，但 $A$ 为 $d=n-m$ 阶。这一较弱不等式即使成立也不足以推出第 2357 行。例如 $d=m=1$ 时常矩阵 $[2]$ 满足所写上界和行列式下界，却不趋于单位阵。由第 2343 行的楔积恒等式，$G=\operatorname{tr}A/d$，所以第 2349 行实际给出 $|\operatorname{tr}A-d|\le dCe^{-\eta t}$。结合行列式下界，对充分大时间使用 $d$ 阶的引理 5.18，即得所需估计。有限时段另由紧性控制。

**Lean 范围。** [exponential_matrix_convergence](../LeanWorkspace/KAWA/MatrixApplication.lean#L43)在任意阶数下验证矩阵推论，另见引理 5.18 审阅。纤维上的楔积、统一解析估计和光滑收敛尚未贯通。

### 4. 第 41 页的迹与行列式

[第 1357–1360 行](https://arxiv.org/pdf/1508.04823v5#page=41)第一行的矩阵迹不等式正确。第 1359 行化为相对特征值的标量式时，倒数和漏了 $n-1$ 次幂。取 $n=3$ 且所有 $\lambda_i=1$，原印式要求 $3\le3/2$。对于任意正维数和所有 $\lambda_i>0$，正确结论为

$$
\sum_j\lambda_j\le
\frac{1}{(n-1)!}\left(\sum_j\lambda_j^{-1}\right)^{n-1}\prod_k\lambda_k .
$$

展开右侧的幂，对每个 $j$，取所有不含 $j$ 且其他下标各用一次的项，恰有 $(n-1)!$ 项。乘积并约去阶乘后贡献 $\lambda_j$。余项均非负，$n=1$ 时空乘积取 1，结论仍成立。这一遗漏不影响第 1357 行的矩阵结论。**Lean 范围。** [trace_scalar_printed_counterexample](../LeanWorkspace/KAWA/TraceDet.lean#L87) 和 [trace_scalar_corrected](../LeanWorkspace/KAWA/TraceDet.lean#L94)分别证明了原印标量式的反例与一般订正。[relative_trace_det](../LeanWorkspace/KAWA/TraceDet.lean#L141)验证了对任意两个同阶正定 Hermitian 矩阵的相对迹与行列式不等式。具体流估计尚未完成。

### 5. 其他需补证或核实的细节

以下各项尚无完整的 Lean 订正证明。

| 位置 | 审阅与补证 |
|---|---|
| [第 8 页，第 231–238 行](https://arxiv.org/pdf/1508.04823v5#page=8)及[第 14 页，第 446–454 行](https://arxiv.org/pdf/1508.04823v5#page=14) | Hölder 范数比较不同点张量时没有明确平行移动路径。可固定小于单射半径的距离阈值，对近点取唯一短测地线，对远点以一致范数控制。须证明所采用范数与讲义所需估计相容。 |
| [第 15 页，定理 3.5 的证明，第 475–485 行](https://arxiv.org/pdf/1508.04823v5#page=15) | 一般大 Hölder 空间中平移未必范数连续。以 $k=2$ 为例，取时间函数 $(t-1/2)_+^{\alpha/2}$，右移 $\varepsilon$ 后的差在 $1/2$ 和 $1/2+\varepsilon$ 的时间 Hölder 商等于 $1$。这个例子只反驳第 485 行给出的普遍理由。可用配好初始各阶导数的光滑 Taylor 多项式乘短时间截断，保证正性。残差在零时有足够阶消失，零延拓后最高所需导数有更高 Hölder 正则性，再以插值证明平移收敛。 |
| [第 31 页，式 (4.4)，第 1019–1027 行](https://arxiv.org/pdf/1508.04823v5#page=31) | 在 $t>T$ 时，第 1023 行把 $\varepsilon$ 下界放大为 $t\varepsilon/T$，未获支持。直接写 $\alpha+dd^c\psi+(T-t)(\omega_0-\alpha)/T$，用紧性给出的固定背景界，取足够小的 $\delta$，即可在整个双侧邻域得到 $\varepsilon\omega_0/2$ 下界。 |
| [第 34 页，命题 4.15，第 1129–1141 行](https://arxiv.org/pdf/1508.04823v5#page=34) | $\nu>1$ 时 $1-\nu<0$，第 1136 行不能将两个下界如此加权。先证 $0<\nu\le1$，再用 $\psi\le0$ 和 $\nu=1$ 的结果推出所有 $\nu>1$ 的结论。 |
| [第 42–43 页，第 1395–1427 行](https://arxiv.org/pdf/1508.04823v5#page=42) | 第 1395 行的初始度量应为 $\omega_0$。第 1421 行所写差势正性未直接得到。极大点处只需使用第 1418 行分子与分母中两个实际流度量的正定性，以及分子的矩阵不超过分母。 |
| [第 49 页，命题 5.7，第 1581 行](https://arxiv.org/pdf/1508.04823v5#page=49) | 在纤维典范丛平凡时 Serre 对偶给 $H^1(X_y,T^{1,0}X_y)^*\simeq H^{d-1}(X_y,\Omega^1_{X_y})$。应用纤维维数 $d$，并保留对偶。只比较维数时取对偶不改变维数。 |
| [第 62–63 页，第 2075–2082 行](https://arxiv.org/pdf/1508.04823v5#page=62) | 同时使用迹与行列式的误差时可取较小指数 $\min(\eta,1/4)$，先在误差小于 1 的时间段使用 5.18，再扩大常数。所需矩阵步骤见上文，流的输入估计尚待验证。 |
| [第 75–76 页，第 2493–2525 行](https://arxiv.org/pdf/1508.04823v5#page=75) | 由 $\lambda_t(y,z)=(y,e^{t/2}z)$ 得逆映射为 $\lambda_{-t}$。第 2524–2525 行的 $\lambda_{1/t}$ 不满足逆映射恒等式。非平凡格覆盖的整个 $p^{-1}(K')$ 一般非紧，应在均匀覆盖邻域选单张局部逆的紧像 $K$。所有 $\lambda_{-t}(K)$ 包含于 $[0,1]\times K$ 在 $(s,y,z)\mapsto(y,sz)$ 下的紧像。 |
| [第 9 页，第 260 行](https://arxiv.org/pdf/1508.04823v5#page=9)、[第 26 页，第 853–856 行](https://arxiv.org/pdf/1508.04823v5#page=26)、[第 78–79 页，第 2582、2600 行](https://arxiv.org/pdf/1508.04823v5#page=78) | 若采用前文实黎曼体积，$V=\int_X\omega^n/n!$，后文若沿用顶次积分记号应说明重归一化。常数因子不影响有界性、塌缩或增长阶。第 2604 行的 $n-2$ 次幂要求 $n\ge2$。在连通曲线情形由顶次积分为零直接得到类为零。 |

### 两处已机检的矩阵推理和替代证明

**式 (4.4)。** [一维反例和修正](../LeanWorkspace/KAWA/BarrierHessian.lean#L26)取 $H=1$、$\alpha=1/2$、$T=1$、$\varepsilon=1/2$、屏障 Hessian 为零。对任意 $\delta>0$ 取 $t=T+\delta$。原中间下界为 $1/2$，实际值为 $1/2-\delta/2$。改用 $\varepsilon H+(t-T)\chi$，再由背景的开性和紧性得到双侧邻域内的 $\varepsilon H/2$ 界。[完整类型测试](../checks/BarrierHessian.txt)包含原推理的否定和最终估计。

**式 (4.5)。** [对每个 $\nu>1$ 的反例](../LeanWorkspace/KAWA/WeightedBarrier.lean#L29)取 $H=\alpha=1$、$\varepsilon=1$、屏障 Hessian 为零、近似势 Hessian 为 $(\nu-1)^{-1}$。端点加权矩阵等于零。改用 $\mu=\min(1,\nu)$，[由 nef 构造近似势](../LeanWorkspace/KAWA/WeightedBarrier.lean#L103)并保留完整时间邻域估计。[测试](../checks/WeightedBarrier.txt)核对了两种结果。

两处反例均针对由单侧不等式推出矩阵下界的推理，未给出反驳全局存在命题的紧 Kähler 流形，故不额外计为两项原结论否定。[命题 4.15 的直接证明](../LeanWorkspace/KAWA/SingularPotential.lean)使用 4.10。由速度界 $\dot\varphi\ge A\psi-A$ 取 $r=\max(0,T-\nu/A)$。在 $[r,T)$ 上，$(t-r)A\le\nu$ 且 $\psi\le0$，所以 $\varphi(t)\ge\varphi(r)+\nu\psi-\nu$。前段为紧时间区间，由连续性和唯一性取得共同常数。最后吸收屏障平移的常数。[标量版本](../LeanWorkspace/KAWA/SingularApplication.lean#L95)允许输入未经归一化的屏障。

### 6. 第 15 页平移论证与第 18 页常数的补充核实

[HolderShift](../LeanWorkspace/KAWA/HolderShift.lean) 和[完整类型调用](../checks/HolderShift.txt)对每个 $0<\beta<1$ 证明了时间函数 $(t-1/2)_+^\beta$ 是常数为 1 的 Hölder 函数，并在初值附近恒等于零。每个 $0<\varepsilon\le1/2$ 的零填充右移差都有一个恰等于 1 的 Hölder 商，故半范数不能趋零。对任意赋范交换加法群值函数 $f$，若 $f(0)=0$，原函数在 $[0,1]$ 有指数 $\gamma>\beta$ 的 Hölder 常数 $C$，已证
$$
\|f_\varepsilon-f\|_\infty\le C\varepsilon^\gamma,
\qquad [f_\varepsilon-f]_\beta\le 2C\varepsilon^{\gamma-\beta}.
$$
该反例针对从一般函数空间归属推断平移连续的理由。讲义具体选取的残差仍可能满足所需估计，尚需时空高阶正则性与零时截断，定理 3.5 仍未完成。

[引理 3.7 的证明](https://arxiv.org/pdf/1508.04823v5#page=18)要求 $A>0$，随后给出的 $1+\sup\log(\hat\omega_t^n/\Omega)$ 在体积任意缩放时未必为正。固定体积后，[实际证明](../LeanWorkspace/KAWA/PotentialBound.lean#L83)由紧性取对数绝对值的上界 $M$，再取 $A=\max(M,1)$，使用非严格的比较原理。此改动属于证明细节。初始度量版本同时选好背景和统一常数，未要求一个常数对任意归一化通用。

### 第 5 章补充核读

- [式 (5.6) 的论证](https://arxiv.org/pdf/1508.04823v5#page=40)在非紧时间区间上不能单凭下半连续性断定存在绝对最小值。先在任意有限闭时空柱上取极值，检查零时刻及正时刻两种情形，并证明所得常数与终时无关。[机检证明](../LeanWorkspace/KAWA/NormalizedLower.lean)也覆盖极点。这属于证明步骤的补全。
- [第 42–43 页的初值比较](https://arxiv.org/pdf/1508.04823v5#page=42)中，初始度量下标与差势正性有上述问题。[初值有序版](../LeanWorkspace/KAWA/NormalizedOrder.lean)直接比较两条流度量。另有任意两个初值的证明，使用一次固定的正参数和两次极限。未由此验证积分总质量公式。
- [第 47 页，引理 5.6](https://arxiv.org/pdf/1508.04823v5#page=47)的拉回顶次楔积平凡化余法丛的行列式。平凡化秩为 m 的余法丛本身可以取 m 个坐标一形式的拉回。伴随同构的独立复核给出直接使用换图行列式的证明。这是原证表述问题，不否定结论。

## 四、自行订正的几何充分定理及证明

**定理。** 设 $\pi:(M,g_M)\to(B,g_B)$ 是非空闭连通黎曼流形间的光滑纤维丛，纤维连通。令 $g_t$ 为 $M$ 上一族黎曼度量，$h=\pi^*g_B$。除 $\delta_t=\|g_t-h\|_{C^0(g_M)}\to0$ 外，假设存在 $0\le\eta_t<1$，$\eta_t\to0$，使充分大 $t$ 时在所有实切向量上

$$
g_t\ \ge\ (1-\eta_t)^2 h.
$$

则 $(M,g_t)$ 在 Gromov–Hausdorff 意义下收敛到 $(B,g_B)$。这里增加了实质性条件，故本定理单独登记。

**证明。** 以 $g_M$ 正交补给出水平分布。$d\pi$ 在各水平空间上为线性同构，逆映射范数由紧性一致有界，记界为 $A$。任意基底最短测地线从指定起点的水平提升存在到终点，因水平提升满足光滑常微分方程且全空间紧。其背景长度不超过基底长度的 $A$ 倍。

纤维内任意两点可由背景长度至多 $H$ 的竖直路连接，$H$ 可统一选取。事实上，用有限个闭包包含于平凡化邻域的开集覆盖基底，在每个固定紧连通模型纤维上选辅助黎曼度量。各闭包与模型纤维的积上，竖直度量一致有上界。取这些长度比较常数乘模型纤维直径的最大值即可。

对任意 $x,y\in M$，把从 $\pi x$ 到 $\pi y$ 的最短测地线从 $x$ 水平提升，再在终纤维内连接到 $y$。所得路径的投影长度为 $b=d_B(\pi x,\pi y)$，背景长度至多 $AD+H$，其中 $D=\operatorname{diam}B$。当 $b=0$ 时只取竖直路即可。由张量误差，对每个切向量 $v$ 有

$$
(1-\eta_t)|d\pi v|_{g_B}\le |v|_{g_t}
\le |d\pi v|_{g_B}+\sqrt{\delta_t}|v|_{g_M}.
$$

左式沿所有连接路积分再取下确界，右式只沿刚构造的路积分，得

$$
(1-\eta_t)b\le d_t(x,y)\le b+\sqrt{\delta_t}(AD+H).
$$

记 $q_t=\max(\eta_tD,\sqrt{\delta_t}(AD+H))\to0$。取 $F=\pi$，每条纤维任选一点得截面 $G$。刚证不等式给出 $F$ 的距离失真至多 $q_t$，将端点换成 $G$ 的像给出 $G$ 的同一界。又 $FG=\mathrm{id}$，$d_t(x,GFx)\le q_t$。故[第 10 页，式 (2.5)–(2.8)](https://arxiv.org/pdf/1508.04823v5#page=10)全部成立，证毕。

### 讲义中流的应用，独立于 5.17 的条件性纸面补证

[第 71 页，第 2390–2392 行](https://arxiv.org/pdf/1508.04823v5#page=71)希望用 (5.20) 和 5.23 推出 5.5 中的距离收敛。下面只讨论讲义的无奇异纤维情形，取非空连通的紧基底与全空间，纤维连通。用 $\omega_t$ 表示[第 51 页，式 (5.19)](https://arxiv.org/pdf/1508.04823v5#page=51)的归一化流，令 $\beta=f^*\omega_Y$。这里明确列出所用的上游估计，**没有在 Lean 中证明这些估计对该流成立**。

**下界。** 设 $\lambda_1,\ldots,\lambda_m$ 是 $\beta$ 相对 $\omega_t$ 的正特征值。由[第 61 页，式 (5.45)](https://arxiv.org/pdf/1508.04823v5#page=61)及[第 69 页，第 2313–2329 行](https://arxiv.org/pdf/1508.04823v5#page=69)中的 $F$ 估计和式 (5.59)，有一致界

$$
\sum_{i=1}^m\lambda_i\le m+Ce^{-t/8},\qquad
\prod_{i=1}^m\lambda_i=F e^{-\varphi-\dot\varphi}=1+O(e^{-ct})
$$

其中 $c>0$ 可减小。乘积等式由第 2323 行的楔积展开得出，只用了 $F$ 的双边控制，不用第 2355 行。取充分大时间，对这些特征值组成的 $m$ 阶正定对角矩阵用引理 5.18，即得 $\max_i\lambda_i\le1+r_t$，其中 $r_t\ge0$ 与点无关且趋零。因此 $\omega_t\ge b_t\beta$，$b_t=(1+r_t)^{-1}\to1$。沿任意上方路径积分给出 $d_t(x,y)\ge\sqrt{b_t}\,d_Y(fx,fy)$。若已独立证明 (5.20)，可直接应用上面的订正定理，取 $\eta_t=1-\sqrt{b_t}$。

**只为得到距离上界，也可绕开 (5.20)。** 记 $Q_t=\omega_t-b_t\beta\ge0$，$u_t=\operatorname{tr}_{\omega_0}Q_t$。[第 54 页，第 1757–1759 行](https://arxiv.org/pdf/1508.04823v5#page=54)给出同调演化式，[第 60 页，式 (5.44)](https://arxiv.org/pdf/1508.04823v5#page=60)给出 $\omega_t\le C\omega_0$。由[迹与楔积公式](https://arxiv.org/pdf/1508.04823v5#page=7)、Stokes 定理及 $[\omega_{\rm SRF}]=[\omega_0]$，

$$
\int_Xu_t\,\omega_0^n
=n\int_X\bigl(e^{-t}\omega_0+(1-e^{-t}-b_t)\beta\bigr)\wedge\omega_0^{n-1}
\longrightarrow 0.
$$

固定端点 $x,y$，按上面的提升法取分段光滑路 $\gamma$，其投影长度为 $d_Y(fx,fy)$。把路分成有限段，每段的像紧含于一张坐标图。在每张图内独立地将该段平移一个半径 $\rho$ 球内的坐标向量 $a$，$\rho$ 足够小，记平移后的段为 $\gamma_a$。所有这些段留在固定紧子图内，速度一致有界。由于 $0\le Q_t\le u_t\omega_0$，以所对应的实二次型定义半正形式的路长，Fubini 定理与坐标体积比较给出

$$
\int_{|a|<\rho}L_{Q_t}(\gamma_a)\,da
\le C_\gamma\int_X \sqrt{u_t}\,\omega_0^n\longrightarrow0 .
$$

具体说，对每个路径参数，平移变量到坐标点的雅可比为 1，速度界可提出积分，最后用 Cauchy–Schwarz 和上式的 $L^1$ 收敛。先固定 $\rho$，每段就能选取依赖 $t$ 的平移，使其 $Q_t$ 长度趋零。各段的 $\beta$ 长度随平移连续，故与原段之差一致为 $o_{\rho\downarrow0}(1)$。在原端点与平移后端点之间插入坐标短线段，借 $\omega_t\le C\omega_0$，全部接缝的长度为 $O_\gamma(\rho)$。再用 $L_{\omega_t}\le \sqrt{b_t} L_\beta+L_{Q_t}$，先令 $t\to\infty$，再令 $\rho\downarrow0$，得到 $\limsup d_t(x,y)\le d_Y(fx,fy)$。

因 $d_t\le\sqrt C\,d_0$，这些距离函数在紧空间 $X\times X$ 上等度连续。结合逐点上下界及有限网逼近可知收敛一致。仍取 $f$ 和任意截面，即得所需的四条近似关系。由[第 38 页，第 1268–1269 行](https://arxiv.org/pdf/1508.04823v5#page=38)回到原时间 $s=e^t-1$，原始解 $\widetilde\omega(s)/s=(1+1/s)\omega_t$，额外因子趋一且直径一致有界。这样只得到距离收敛，不推出张量 $C^0$ 收敛或定理 5.17。

**Lean 范围。** [ghConverges_of_path_comparison](../LeanWorkspace/KAWA/LengthComparison.lean#L26)验证抽象路径长度判据。水平提升、统一纤维直径、张量对长度的控制和流的具体应用仍为纸面论证。完整几何订正版和原定理的几何否定均未通过端到端机器验证。

## 五、§2 中受约定影响的边界

* **连通性。** [第 4 页，引理 2.1，第 109–112 行](https://arxiv.org/pdf/1508.04823v5#page=4)若允许不连通流形，两份相同紧 Kähler 流形的不交并上，零势与两分支分别取 $0,1$ 的势都给出零形式，却不差一个全局常数。建议解释为每个连通分支相差常数，或明确通常的连通约定。[potential_unique_on_component](../LeanWorkspace/KAWA/Pluriharmonic.lean#L174)、[potential_nonunique_of_not_preconnected](../LeanWorkspace/KAWA/Pluriharmonic.lean#L218) 与 [potential_unique_iff_preconnected](../LeanWorkspace/KAWA/Pluriharmonic.lean#L246)分别给出逐分支唯一性、不连通反例构造及紧情形的精确充要条件（允许空空间）。[一般存在性及逐分支唯一性](../QinBridge/KawaQin/Potential.lean)已证。每个固定的恰当形式满足单一常数结论，当且仅当 X 预连通。[不连通见证](../QinBridge/KawaQin/Disconnected.lean)含两点空间和任意非空紧 Kähler 流形的不交双副本。若按连通流形约定读原文，则完整原句成立。本清单按允许不连通的字面读法保守计入反例及订正。
* **零维与空空间。** [第 5 页，第 126 行](https://arxiv.org/pdf/1508.04823v5#page=5)声称 $\mathcal C_X\cap(-\mathcal C_X)=\varnothing$。若准许零维，单点上没有非零切向量，零形式满足正定性判据，零类同时属于两锥。空空间也有同样问题。对非空正维，若某正类和其相反类都有正代表，二者之和为严格正的 $dd^c\varphi$，与极大点处复 Hessian 半负矛盾。[zero_mem_kahlerCone_iff](../LeanWorkspace/KAWA/KahlerClass.lean#L77) 与 [kahlerCone_disjoint_neg_iff](../LeanWorkspace/KAWA/KahlerClass.lean#L94) 给出了当前坐标形式及商类模型内的精确边界，后者右侧为 $\operatorname{Nonempty}(X)\land 0<n$。[zero_dimensional_witness](../LeanWorkspace/KAWA/Boundary.lean#L12) 在单点空间 $\mathrm{Fin}(0)\to\mathbb C$ 上显式构造了反例。这不裁定作者是否默认排除了退化情形。
* **空解析集。** [第 8 页，第 242–250 行](https://arxiv.org/pdf/1508.04823v5#page=8)的字面定义包含空集，且空集不能写成两个真解析子集的并。于是空集按此定义不可约，但其奇异集不可能真包含于自身。应对真包含及维数结论明确非空范围或约定空集维数。Lean 已验证[空集解析](../LeanWorkspace/KAWA/AnalyticOperations.lean#L33)及[字面不可约](../LeanWorkspace/KAWA/AnalyticOperations.lean#L190)，尚未形式化一般奇异集定理。
* **零截面维数。** [第 9–10 页，第 274–279 行](https://arxiv.org/pdf/1508.04823v5#page=9)的 $\limsup$ 在某些次数 $h^0=0$ 时需按扩展实数规定 $\log0=-\infty$，或在有非零截面的次数中取上极限。若某次有非零截面，其正整数幂保证存在无穷多个这样的次数。首项 $\ell=1$ 可略去。Lean 仍需证明选定表达与约定等价，不得直接用实对数在零点的默认值。
