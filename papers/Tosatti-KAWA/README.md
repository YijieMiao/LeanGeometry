# Tosatti · KAWA 讲义的 Lean 4 形式化

[原文 v5](https://arxiv.org/pdf/1508.04823v5) · [逐项状态与源码](docs/Checklist.md) · [依赖次序](docs/order.tsv) · [勘误、反例和订正](docs/Errata.md) · [逐项公理审计](docs/axioms.tsv)

这份工程研究紧 Kähler 流形上的 Kähler–Ricci 流。原文有 52 条编号证明性命题，其中 14 条有完整的本地机检证明，18 条部分完成，20 条尚未完成。已证编号为 2.2、2.3、3.3、3.4、3.7、3.8、3.9、3.10、4.6、4.10、4.11、4.15、5.6 和 5.18。清单按本项目数学核读和 Lean 检验登记，尚未经讲义作者确认。

| 范围 | 总数 | 原结论已证 | 定义已实现 | 反例与订正已证 | 部分完成 | 尚未完成 |
|---|---|---|---|---|---|---|
| 编号证明性命题 | 52 | 14 | 0 | 0 | 18 | 20 |
| 所有追踪项，含未编号步骤、例子、问题和猜想 | 275 | 48 | 23 | 2 | 48 | 154 |

两项反例与订正分别涉及第 5 页 Kähler 锥在零维的边界约定和第 41 页标量迹估计的漏幂。定理 5.23 的反例已处理平坦度量商层面，仍需把张量定义的黎曼距离与商距离衔接。见[范围说明](docs/Errata.md)。

## 复现

本子包保留 Lean 4.36.0、[依赖锁](lake-manifest.json)和原有的 KAWA 声明名。外层 LeanGeometry 使用 Lean 4.35.0，两者有独立的构建入口。从仓库根目录执行下列命令。

```sh
cd papers/Tosatti-KAWA
lake exe cache get
lake build --wfail
lake test --wfail
lake test
lake env python3 scripts/check.py --kernel --jobs 2
```

[公共入口](LeanWorkspace/KAWA.lean)导出讲义模块。[负第一陈类补充](KAWANegative.lean)通过公共入口独立导入已有结果。只使用前者时写 `import LeanWorkspace.KAWA`，需要全部结果时写 `import KAWANegative`。

[Lake 测试](KAWATest.lean)含三个完整类型的回归测试，并遍历库中包括私有声明在内的传递公理依赖。[独立测试脚本](scripts/check.py)另行执行下列检查。

- 逐一执行 [checks](checks/) 与 [review](review/) 的测试文件，每份在独立的 Lean 进程中导入对应公共入口。单独检查补充模块可运行 `lake env lean -DwarningAsError=true --stdin < review/negative-exports.txt`。
- 核对源文件与实际导入模块的集合，逐声明执行 `assert_no_sorry`、`#print axioms` 和 `Lean.collectAxioms`。只允许 `propext`、`Classical.choice`、`Quot.sound`。自动生成的同名引理会分开导入核对。
- 输出 [声明记录](docs/axioms.tsv) 与 [直接依赖](docs/edges.tsv) 的复算版本到 `.lake/audit/`。计数单位是模块与声明名的组合，重复生成的同名声明分行列出。加上 `--kernel` 后逐个使用 leanchecker 重放含声明的模块。

## 核心缺口与文献

1. [引理 2.1](LeanWorkspace/KAWA/ExactForms.lean) 已建立恰当形式、自然映射及其单射等价条件，并处理了[势的唯一性及连通性](LeanWorkspace/KAWA/Pluriharmonic.lean)。存在性需要把全局 Poisson 方程和分部积分接到这里的坐标模型。参见 [Błocki 引理 1.2](https://gamma.im.uj.edu.pl/~blocki/events/tln.pdf#page=4)。
2. [定理 3.5](LeanWorkspace/KAWA/FlowJets.lean) 还缺全非线性抛物方程的短时存在。已知[唯一性](LeanWorkspace/KAWA/FlowUniqueness.lean)不能推出存在。参见 [Amann 的线性抛物理论](https://arxiv.org/abs/1602.02232)。
3. 定理 3.11 需要局部导数界且常数独立于终时。参见 [Sherman 与 Weinkove](https://arxiv.org/abs/1107.1853)。[定理 3.1](LeanWorkspace/KAWA/FlowMaximal.lean) 仍需要短时存在、终时正则性和延拓。
4. [定理 5.2 的补充](KAWANegative.lean) 给出负类背景和给定长期流时的势的一致收敛。长期存在、度量光滑收敛和极限方程尚未贯通。5.3 另需零轨迹外的屏障和局部估计。

更多条目见[完整数据](docs/progress.tsv)和[参考文献编号](docs/references.tsv)。仓库只收录形式化源码、独立测试和研究记录。文献链接指向公开版本。
