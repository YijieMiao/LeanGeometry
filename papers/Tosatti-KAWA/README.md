# Tosatti · KAWA 讲义的 Lean 4 形式化

[原文 v5](https://arxiv.org/pdf/1508.04823v5) · [逐项状态与源码](docs/Checklist.md) · [交互依赖图](docs/Dependencies.html) · [依赖次序](docs/order.tsv) · [勘误、反例和订正](docs/Errata.md) · [逐项公理审计](docs/axioms.tsv)

[积分与椭圆方程扩展](QinBridge/) · [主陈述独立复核](docs/IndependentReview.md) · [极限质量核对](docs/MassAudit.md) · [验证报告](docs/Verification.md) · [近期证明与尚缺条件](docs/NewResults.md)

这份工程研究紧 Kähler 流形上的 Kähler–Ricci 流。原文 52 条编号证明性命题中，已有 15 条原结论的证明，1 条有不连通反例及完整订正。已证编号为 2.2、2.3、3.3、3.4、3.7、3.8、3.9、3.10、4.6、4.10、4.11、4.15、5.6、5.18 和 6.4。引理 2.1 按通常连通约定也有完整证明，统计只计入反例及订正一栏。清单按本项目数学核读和 Lean 检验登记，尚未经讲义作者确认。

| 范围 | 总数 | 原结论已证 | 定义已实现 | 反例与订正已证 | 部分完成 | 尚未完成 |
|---|---|---|---|---|---|---|
| 编号证明性命题 | 52 | 15 | 0 | 1 | 17 | 19 |
| 所有追踪项，含未编号步骤、例子、问题和猜想 | 275 | 52 | 24 | 3 | 54 | 142 |

其余两项反例与订正涉及第 5 页 Kähler 锥在零维的边界约定和第 41 页标量迹估计的漏幂。定理 5.23 的反例已处理平坦度量商层面，仍需把张量定义的黎曼距离与商距离衔接。见[范围说明](docs/Errata.md)。

## 可直接调用的主结果

- [引理 2.1](QinBridge/KawaQin/Potential.lean) 对任意紧 Kähler 流形构造光滑实势，并证明逐分支唯一。单一全局常数形式等价于预连通性。[两个具体反例](QinBridge/KawaQin/Disconnected.lean)包括任意非空紧 Kähler 流形的双副本。见[逐量词测试](QinBridge/checks/PoissonPublic.txt)。
- [命题 6.4](QinBridge/KawaQin/CalabiYau.lean) 对给定长期解证明体积有统一上界当且仅当实第一陈类消失。两种体积约定均有[完整类型测试](QinBridge/checks/CalabiYau.txt)。证明用逐分支的 Poisson 方程求出常迹代表，结合体积多项式和迹变分。
- [第 4 节体积判据](QinBridge/KawaQin/Big.lean)给出有限正终时的非塌缩与终点类 nef 且 big 的等价性，适用于任意代表。奇性形成集和 Null 子簇尚需独立处理。
- [第 6 节数值维数](QinBridge/KawaQin/NumericalDimension.lean#L139)给出非空紧流形上任意全时解的体积增长指数。对所有非负时间用 $(1+t)^k$，或只对 $t\ge1$ 用 $t^k$，双边界都等价于 $k=\nu(K_X)$，与初始度量无关。[首项与余项](QinBridge/KawaQin/CanonicalGrowth.lean#L67)保留 $2\pi$ 归一化。猜想 6.3 所需的 Kodaira 维数等式仍未证明。

## 查找声明与依赖

解压源码后用浏览器打开 [docs/Dependencies.html](docs/Dependencies.html)，可按编号、状态和 Lean 名称筛选，并查看直接前提、依赖该结论的后续项目及全部前置项。275 项清单与方程、参考文献合计 498 个节点。GitHub 网页阅读可直接使用[逐项清单](docs/Checklist.md)。

进度表更新后运行 `python3 scripts/catalog.py` 和 `python3 scripts/explorer.py`，再运行 `node scripts/check_explorer.cjs` 验证依赖图选择与筛选。

## 复现

本子包保留 Lean 4.36.0、[依赖锁](lake-manifest.json)和原有的 KAWA 声明名。外层 LeanGeometry 使用 Lean 4.35.0，两者有独立的构建入口。从仓库根目录执行下列命令。

```sh
cd papers/Tosatti-KAWA
lake exe cache get
lake build --wfail
lake test --wfail
lake test
lake env python3 scripts/check.py --jobs 2
```

[公共入口](LeanWorkspace/KAWA.lean)导出讲义模块。[负第一陈类补充](KAWANegative.lean)通过公共入口独立导入已有结果。只使用前者时写 `import LeanWorkspace.KAWA`，使用负类补充时写 `import KAWANegative`。引理 2.1 和命题 6.4 的完整证明还需要进入 [QinBridge](QinBridge/README.md) 子包编译，并从 `import KawaQin` 调用。该入口也导出父包和负类补充。

[Lake 测试](KAWATest.lean)含三个完整类型的回归测试，并遍历库中包括私有声明在内的传递公理依赖。[独立测试脚本](scripts/check.py)另行执行下列检查。

- 逐一执行 [checks](checks/) 与 [review](review/) 的测试文件，每份在独立的 Lean 进程中导入对应公共入口。单独检查补充模块可运行 `lake env lean -DwarningAsError=true --stdin < review/negative-exports.txt`。
- 核对源文件与实际导入模块的集合，逐声明执行 `assert_no_sorry`、`#print axioms` 和 `Lean.collectAxioms`。只允许 `propext`、`Classical.choice`、`Quot.sound`。自动生成的同名引理会分开导入核对。
- 输出 [声明记录](docs/axioms.tsv) 与 [直接依赖](docs/edges.tsv) 的复算版本到 `.lake/audit/`。计数单位是模块与声明名的组合，重复生成的同名声明分行列出。加上 `--kernel` 后逐个使用 leanchecker 重放含声明的模块。

## 核心缺口与文献

1. [第 4 页](https://arxiv.org/pdf/1508.04823v5#page=4)由引理 2.1 得到的 [H¹˒¹ 到实 de Rham 上同调的单射](QinBridge/KawaQin/Potential.lean)已证。有限维性还缺紧流形的相应定理。势方程的解析背景见 [Błocki 引理 1.2](https://gamma.im.uj.edu.pl/~blocki/events/tln.pdf#page=4)。
2. [定理 3.5](LeanWorkspace/KAWA/ScalarLogFlow.lean)已归约到标量全非线性抛物方程。已证[任意阶初值相容及光滑截断](LeanWorkspace/KAWA/InitialJets.lean)、[主符号正性](LeanWorkspace/KAWA/ParabolicSymbol.lean)、[实际残差的坐标平移收敛](LeanWorkspace/KAWA/ShiftJets.lean)和[唯一性](LeanWorkspace/KAWA/FlowUniqueness.lean)。仍缺函数空间与一般初值问题的短时存在。参见 [Amann 的线性抛物理论](https://arxiv.org/abs/1602.02232)。
3. [定理 3.11](LeanWorkspace/KAWA/CalabiInvariant.lean)尚缺终时无关的局部高阶估计。参见 [Sherman 与 Weinkove](https://arxiv.org/abs/1107.1853)。[定理 3.1](LeanWorkspace/KAWA/FlowMaximal.lean)已在[局部正阶导数界下](LeanWorkspace/KAWA/TerminalMetric.lean)得到光滑终值势和终时正定性。仍需短时存在、正阶估计与延拓。
4. [定理 5.2](QinBridge/KawaQin/TensorLimit.lean)已证负类情形的弱迹收敛与光滑闭形式子列极限的 Einstein 方程。按第 5 节给定全时解，已证[紧性与收敛的等价判据](QinBridge/KawaQin/FlowCompactness.lean)。[归约到单位时间中点](QinBridge/KawaQin/Midpoint.lean)后，还需初值无关的正阶内部估计。[第 42 页的质量计算](QinBridge/KawaQin/GeneralMass.lean)对给定归一化流及相应屏障成立，5.3 所需极点集恰为 Null 的一般屏障仍须构造。

更多条目见[完整数据](docs/progress.tsv)和[参考文献编号](docs/references.tsv)。仓库收录形式化源码、独立测试和研究记录。文献链接指向公开版本。
