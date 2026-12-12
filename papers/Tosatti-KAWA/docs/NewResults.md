# 从第 3 节的终时问题到第 6 节的体积增长

本页把已完成的数学推论、尚未从原假设导出的估计和自行提出的订正分开。原文编号依据 [Tosatti 讲义 v5](https://arxiv.org/pdf/1508.04823v5)。[逐项清单](Checklist.md)以原文结论为计数单位。新增引理有独立用途时不重复计入原文定理数。

## 1. 第 6 节的增长次数

令 $X$ 是非空紧 Kähler 流形，$n$ 为复维，$\omega_0$ 是初始 Kähler 形式。这里沿用[讲义第 78–79 页](https://arxiv.org/pdf/1508.04823v5#page=78)的约定，$V(t)=\int_X\omega(t)^n$。实黎曼体积是 $V(t)/n!$。

对 nef 类 $c$ 及任一代表 $a$，记

$$
I_j=\int_X\omega_0^{n-j}\wedge a^j,\qquad
\nu(c)=\max\{j\in\{0,\ldots,n\}:I_j\ne0\}.
$$

这里使用 [McCleerey 式 (1.1) 后的混合交数定义](https://intlpress.com/site/pub/files/_fulltext/journals/pamq/2018/0014/0003/PAMQ-2018-0014-0003-a009.pdf#page=2)，另见[公开预印本](https://arxiv.org/abs/1905.02858)。该文讨论伪有效锥边界，在上述定义中也允许 $j=n$。Lean 中的有限上确界函数在所有类上都能求值。本项目只在非空紧 Kähler 流形的 nef 类上解释为数值维数，不延伸为一般伪有效类的定义。

- [混合交数](../QinBridge/KawaQin/Intersections.lean)按交错顶次楔积计算，槽位集合的基数是 $j$。[系数提取](../QinBridge/KawaQin/Growth.lean#L29)给出 $\binom nj I_j$ 并证明 $I_j$ 与 $a$ 的选择无关。
- [单调性](../QinBridge/KawaQin/Monotonicity.lean)表明两背景的同一 nef 射线有统一体积比较常数，常数在选择斜率与时间前给出。结合[正多项式估计](../LeanWorkspace/KAWA/PositivePolynomial.lean)，可证明[数值维数不依赖背景](../QinBridge/KawaQin/NumericalDimension.lean#L98)，$\nu(c)=0$ 当且仅当 $c=0$，$\nu(c)=n$ 当且仅当该 nef 类为 big。
- 给定一条在 $[0,\infty)$ 存在的 Kähler–Ricci 流，$c=-c_1(X)$ 自动是 nef。令 $d=\nu(c)$，取 $[a]=c$，不把 $2\pi$ 吸收进 $a$。由[首项与余项定理](../QinBridge/KawaQin/CanonicalGrowth.lean#L67)有 $I_d>0$，且

$$
V(t)=\binom nd(2\pi)^d I_d t^d+O(t^{d-1}).
$$

$d=0$ 时余项恒为零。对每个预先给定的自然数 $k$，以下三个条件等价。各行的常数允许不同。

1. $k=\nu(-c_1(X))$。
2. $\exists C>0,\ \forall t\ge 0,\ C^{-1}(1+t)^k\le V(t)\le C(1+t)^k$。
3. $\exists C>0,\ \forall t\ge 1,\ C^{-1}t^k\le V(t)\le Ct^k$。

[两个方向的证明和对初值的独立性](../QinBridge/KawaQin/NumericalDimension.lean#L139)均直接对实际流成立。参见[首项测试](../QinBridge/checks/CanonicalGrowth.txt)和[量词与等价式测试](../QinBridge/checks/NumericalDimension.txt)。

**与猜想 6.3 的区别**在于原文使用 Kodaira 维数 $\kappa(X)$，并把未平移的幂界写到 $t=0$。本项目[对任意给定的非空长期流证明](../QinBridge/KawaQin/CanonicalGrowth.lean#L59)，正指数在零时刻的这个上界与 $V(0)>0$ 矛盾。上面两种时间处理属于自行订正。尚未在 Lean 中给出具体 $\kappa>0$ 的几何反例，也没有证明 $\kappa\ge0$、$\kappa=\nu$ 或丰沛猜想。6.3 仍为部分完成。

命题 6.4 不需要这些额外结论。[直接证明](../QinBridge/KawaQin/CalabiYau.lean)适用于任意复维和不连通流形。[讲义二次混合项的专门化](../QinBridge/KawaQin/Growth.lean)在 $n\ge2$ 时从真实总体积有界推出典范类二次混合交数为零及第一陈类为零，包含选取两个槽位的证明。这里先用分支上的 Poisson 方程和迹刚性得到零类，再得全部正次混合项消失。[独立调用](../QinBridge/checks/Growth.txt)已覆盖这个方向。

## 2. 定理 3.5 的短时存在

[初值相容性](../LeanWorkspace/KAWA/InitialJets.lean)由方程确定任意阶初值导数，并在给定实际解之前构造光滑试探势。[式 (3.7) 的坐标版本](../LeanWorkspace/KAWA/ShiftJets.lean#L489)对实际对数行列式残差给出固定有限紧图覆盖上的抛物 Hölder 平移收敛，见[独立测试](../checks/ShiftJets.txt)。还需要比较讲义用背景协变导数及平行移动定义的范数，建立相应 Banach 空间、线性抛物初值同构和非线性解的正则性。已有工作不能给出任意初值的短时解。

## 3. 第 3.4 节的极限势和终时正性

按原文反设 $0<T_{\max}<T_{\rm class}$，先选择 $S>T_{\max}$、背景斜率、正体积和误差常数 $A$，再对每一条解使用势的速度界。结合[终时紧性](../LeanWorkspace/KAWA/TerminalJets.lean)，[终时定理](../LeanWorkspace/KAWA/TerminalMetric.lean#L65)证明在任意正阶空间导数都在各图紧集上最终有界的条件下，存在唯一光滑极限势，零阶误差至多 $A(T_{\max}-t)$，所有阶空间导数在图中紧集上一致收敛。由 Hessian 极限和推论 3.10 的双边比较推出终值度量正定。度量的直接输出是逐点收敛。[完整类型](../checks/TerminalMetric.txt)包含正阶导数界这个额外输入。

这一步没有导出定理 3.6 所需的全时段、精确常数依赖的估计。一般短时存在、终时两侧时间导数匹配和光滑延拓仍是定理 3.1 的缺口。

## 4. 第 5 节的收敛

[讲义第 38 页](https://arxiv.org/pdf/1508.04823v5#page=38)先固定一条全时解。负第一陈类时，[闭形式紧性](../LeanWorkspace/KAWA/ClosedFormCompactness.lean)与[极限识别](../QinBridge/KawaQin/FlowCompactness.lean)把定理 5.2 的收敛及唯一性归约到各阶局部导数界，并证明逆向蕴含。此处用到的紧性已从局部导数界推出，无需另给候选极限或预设收敛子列。

[时间重标度](../QinBridge/KawaQin/TimeSlab.lean)证明在所有起始时间上有共同的度量双边比较，并无条件处理零阶坐标范数。[最终归约](../QinBridge/KawaQin/Midpoint.lean#L19)还需一个正阶内部估计。该估计针对任意初值、满足固定双边比较的未归一化流，要求在单位时间区间中点的导数界与初值无关，见[独立调用](../QinBridge/checks/Midpoint.txt)。这是定理 3.11 所需的一部分，仍未证明。由任意初值构造全时解则另需定理 3.1。

## 5. 复核记录

本次独立陈述复核使用四个文件的 SHA-256 前 12 位。数值维数与原文指数不同，正阶导数界是待证的额外输入。编译、公理遍历及内核结果分别见[验证报告](Verification.md)。

| 文件 | SHA-256 前缀 |
|---|---|
| CanonicalGrowth.lean | 3d2d1eb69374 |
| NumericalDimension.lean | fcaf4d4f0374 |
| TerminalMetric.lean | 09657993fb72 |
| TerminalJets.lean | e417a4f8d8b8 |
