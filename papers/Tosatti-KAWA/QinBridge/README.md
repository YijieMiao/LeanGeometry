# KAWA 讲义的积分与椭圆方程

本子包沿用父包的复流形、实闭 (1,1) 形式和流的定义，把实度量接到 [DifferentialGeometry v1.0.0](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f)。父包与此包使用同一 Lean 4.36.0 工具链和 Mathlib 提交。此处额外的依赖单独锁在 [lake-manifest.json](lake-manifest.json)。所有引入的第三方源码和二进制缓存都由各自仓库分发。

## 复现

从 `papers/Tosatti-KAWA/QinBridge` 依次运行。父包使用相对路径导入，宜在两个包之间串行运行 Lake 构建。首次从源码构建会编译较多几何分析模块。

```sh
lake exe cache get
lake build --wfail
lake test --wfail
lake test
lake env python3 ../scripts/check.py --jobs 1
LEAN_NUM_THREADS=1 lake env lean -j1 -s65536 -DwarningAsError=true --run ../scripts/ReplayImports.lean --project-only LeanWorkspace.KAWA KAWANegative KawaQin
lake env python3 ../scripts/ExternalReplay/verify.py
```

[公共入口](KawaQin.lean)使用 `import KawaQin`。参见[完整类型调用](checks/)、[逐声明公理](../docs/qin-axioms.tsv)与[依赖边](../docs/qin-edges.tsv)。其中 `inspect.txt` 逐项执行 `assert_no_sorry`、`#print axioms` 和传递公理白名单检查。`edges.txt` 记录本包内部和指向 KAWA 的直接依赖。[本地内核重放](../scripts/ReplayImports.lean)检查两个包的声明，并遍历包括外部依赖的传递公理。[外部复核](../scripts/ExternalReplay/)对导入的 Qin 模块分段重放，明确区分直接重放和超限后的源码编译核验。两种工具均独立于证明库。

## 阅读顺序

1. [实模型](../LeanWorkspace/KAWA/RealModel.lean)、[Gram 行列式](../LeanWorkspace/KAWA/RealGram.lean)、[散度](KawaQin/Divergence.lean)和 [Stokes](KawaQin/Stokes.lean) 确定实、复约定并证明恰当形式的迹积分为零。
2. [梯度](KawaQin/Gradient.lean)和[标量方程](KawaQin/Scalar.lean)给出实拉普拉斯与复拉普拉斯之间的因子 2。标量方程的解与势完全对应。
3. [换测度](KawaQin/VolumeRatio.lean)及[顶次幂](KawaQin/TopPower.lean)在非正定代表上也可计算有符号自交数。[大类](KawaQin/Big.lean)给出商空间上的定义与有限终时的非塌缩判据。
4. [体积变化](KawaQin/FlowVolume.lean)和[体积刚性](KawaQin/VolumeRigidity.lean)使用实黎曼体积。[归一化等价](KawaQin/VolumeNormalization.lean)证明采用讲义第 79 页的顶次幂约定时有界性等价。
5. [负类](KawaQin/NegativeMass.lean)给出速度衰减与质量收敛。[一般质量](KawaQin/GeneralMass.lean)还给出不要求类严格负的极限等式。适用条件见[逐项复核](../docs/MassAudit.md)。

[势的存在性与唯一性](KawaQin/Potential.lean)将上述标量归约接到光滑 Poisson 定理，涵盖零维、空流形和不连通情形。另有[具体反例](KawaQin/Disconnected.lean)。[逐分支常迹代表](KawaQin/ComponentTrace.lean)允许对任意实闭 (1,1) 形式求出同调代表。[命题 6.4](KawaQin/CalabiYau.lean)的证明不依赖 Khovanskii–Teissier 不等式或未证的 Hodge–Riemann 引理。

[长期体积增长](KawaQin/CanonicalGrowth.lean)与[数值维数的判据](KawaQin/NumericalDimension.lean)给出第 6 节的混合交数计算。[光滑收敛判据](KawaQin/FlowCompactness.lean)和[时间重标度](KawaQin/TimeSlab.lean)把第 5 节的一项主要缺口明确为[正阶内部估计](KawaQin/Midpoint.lean)。两者的适用范围见[数学核对记录](../docs/NewResults.md)。
