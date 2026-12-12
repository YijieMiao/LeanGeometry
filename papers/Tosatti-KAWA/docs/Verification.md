# 编译、独立调用与公理审计

讲义以 [arXiv v5](https://arxiv.org/pdf/1508.04823v5) 为底本。原始版本对应个人分支提交 `96c8eaa`。本次增量加入势方程、抛物方程的初始相容性、积分、体积刚性与极限分析。第二批提交为 `edb7814`。此后加入[坐标平移、终时势、重标度紧性与数值维数](NewResults.md)，并[独立复核了混合交数与收敛前提](ReviewLatest.md)。范围见[逐条清单](Checklist.md)，原文假设的核对见[引理 2.1 与命题 6.4](IndependentReview.md)及[第 5 节](MassAudit.md)。

## 已执行的检查

| 目录 | 工具链 | `lake build --wfail` | `lake test --wfail` | `lake test` |
|---|---|---|---|---|
| 仓库根 | Lean 4.35.0 | 通过，3322 个作业 | 通过 | 通过 |
| 讲义主包 | Lean 4.36.0 | 通过，6916 个作业 | 通过 | 通过 |
| QinBridge | Lean 4.36.0 | 通过，12638 个作业 | 通过 | 通过 |

- 主包从公开入口重跑 163 份独立测试，扩展重跑 33 份，共 196 份。完整文件名见[本次验证记录](ValidationRun.txt)。外层仓库的 `python3 .agents/scripts/verify_repository.py` 通过。
- 子包的 `KawaQinTests` 检查所有本地扩展声明。另已从 `import KawaQin` 分别运行[引理 2.1](../QinBridge/checks/PoissonPublic.txt)、[反例](../QinBridge/checks/Disconnected.txt)、[分支常迹](../QinBridge/checks/ComponentTrace.txt)、[命题 6.4](../QinBridge/checks/CalabiYau.txt)，均通过，使用的公理仅有 `propext`、`Classical.choice`、`Quot.sound`。
- 逐名扫描包含主包 2628 行和扩展 432 行，分别有 1112 行和 220 行私有声明。执行 `assert_no_sorry`、`#print axioms` 及传递公理检查，按模块和声明名计数。详见[主包](axioms.tsv)、[扩展](qin-axioms.tsv)、[主包引用](edges.tsv)、[扩展引用](qin-edges.tsv)。
- [项目内核重放](KernelReplay.txt)从导入图读取 221 个本地模块，包括无声明的入口，依次向 Lean 内核重新提交 3060 个安全声明记录，其中 2203 个定理记录。检查范围包括 84435 个传递常量，公理集合恰为上述三项。没有跳过任何本地声明。

## 外部依赖

两个讲义包都锁定 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。扩展仅使用 [DifferentialGeometry 的指定版本](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f)。实散度公式与 Poisson 方程分别在 [Stokes](../QinBridge/KawaQin/Stokes.lean) 和 [Potential](../QinBridge/KawaQin/Potential.lean) 中调用。散度相关模块先从源码构建，其余使用[官方发布缓存](https://github.com/qinz1yang/differential-geometry/releases/tag/v1.0.0)。四个分片全部比对 SHA-256，保留已有源码构建产物。Poisson 目标的 Lake 构建通过，两项外部端点也单独按完整类型调用，公理集合与本项目相同。

多入口同时交给自带 `leanchecker` 时曾在加载中收到信号 11。已改用 Lean 自身的 `Lean.Replay` 接口。项目内核重放与外部模块重放分开，前者把外部模块作为已有导入，但会遍历证明的全部传递公理。外部库导入链单独计算。一次未设计算上限的重放在第 760 个检查点后占用过多资源，停止后改按区间核验。

[外部核验结果](../scripts/ExternalReplay/results.log)覆盖上述三个入口可达的全部 1383 个 Qin 模块，源码已与固定提交逐个核对。1375 个模块的 30628 个安全声明记录经内核直接重放，另有 8 个模块在重放时超出计算限额。对这 8 个模块独立重新编译，对照全部 350 条安全声明的 `ConstantInfo`，包括证明项，未发现差异。

两部分共 30978 条安全记录，去重后有 30815 个名称。全部安全声明，包括私有辅助引理，传递遍历了 115297 个常量，公理仍仅上述三项。外部库另有 4 条编译器生成的 `unsafe` 和 14 条 `partial` 记录，按 Lean 重放语义单列。此次未从源码重编整个 Mathlib，也没有把上述 8 个模块计作直接重放。可移植脚本已单独测试完整公理遍历、超限后的源码比较和继续重放，参见[运行说明](../scripts/ExternalReplay/README.md)。

## 如何复算

先按[主包说明](../README.md)构建、测试并复核主包，再按[扩展说明](../QinBridge/README.md)操作。独立脚本读取各自的 `.lake/audit` 输出。两次分开的内核重放可在 QinBridge 下运行。

```sh
export LEAN_NUM_THREADS=1
lake env lean -j1 -s65536 -DwarningAsError=true --run ../scripts/ReplayImports.lean --project-only LeanWorkspace.KAWA KAWANegative KawaQin
lake env python3 ../scripts/ExternalReplay/verify.py
```

[清单生成脚本](../scripts/catalog.py)从进度表生成 Markdown，检查依赖表、声明名及链接行号范围。[交互图脚本](../scripts/explorer.py)在生成时检查 549 处声明名与源码行匹配、498 个节点及 683 条依赖边，检查无环且无缺失节点。[界面逻辑测试](../scripts/check_explorer.cjs)使用本地 DOM 测试替身，遍历全部节点并检验状态和名称筛选。编译与公理检查不自动判定论文陈述的解释。连通约定、体积归一化和缺失的数学前提仍由逐项审阅单独记录。
