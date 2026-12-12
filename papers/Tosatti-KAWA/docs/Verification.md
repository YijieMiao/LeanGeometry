# 编译、独立调用与公理审计

讲义以 [arXiv v5](https://arxiv.org/pdf/1508.04823v5) 为底本。原始版本对应个人分支提交 `96c8eaa`。本次增量加入势方程、抛物方程的初始相容性、积分、体积刚性与极限分析。范围见[逐条清单](Checklist.md)，原文假设的核对见[引理 2.1 与命题 6.4](IndependentReview.md)及[第 5 节](MassAudit.md)。

## 已执行的检查

| 目录 | 工具链 | `lake build --wfail` | `lake test --wfail` | `lake test` |
|---|---|---|---|---|
| 仓库根 | Lean 4.35.0 | 通过，3322 个作业 | 通过 | 通过 |
| 讲义主包 | Lean 4.36.0 | 通过，6902 个作业 | 通过 | 通过 |
| QinBridge | Lean 4.36.0 | 通过，12610 个作业 | 通过 | 通过 |

- 主包从公开入口重跑 157 份完整类型独立测试。外层仓库的 `python3 .agents/scripts/verify_repository.py` 通过。
- 子包的 `KawaQinTests` 检查所有本地扩展声明。另已从 `import KawaQin` 分别运行[引理 2.1](../QinBridge/checks/PoissonPublic.txt)、[反例](../QinBridge/checks/Disconnected.txt)、[分支常迹](../QinBridge/checks/ComponentTrace.txt)、[命题 6.4](../QinBridge/checks/CalabiYau.txt)，均通过，使用的公理仅有 `propext`、`Classical.choice`、`Quot.sound`。
- 逐名扫描包含主包 2548 行和扩展 324 行，分别有 1058 行和 169 行私有声明。执行 `assert_no_sorry`、`#print axioms` 及传递公理检查，按模块和声明名计数。详见[主包](axioms.tsv)、[扩展](qin-axioms.tsv)、[主包引用](edges.tsv)、[扩展引用](qin-edges.tsv)。
- [项目内核重放](KernelReplay.txt)从导入图读取 207 个本地模块，包括无声明的入口，依次向 Lean 内核重新提交 2872 个安全声明，其中 2077 个定理。检查范围包括 84053 个传递常量，公理集合恰为上述三项。没有跳过任何本地声明。

## 外部依赖

两个讲义包都锁定 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。扩展仅使用 [DifferentialGeometry 的指定版本](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f)。实散度公式与 Poisson 方程分别在 [Stokes](../QinBridge/KawaQin/Stokes.lean) 和 [Potential](../QinBridge/KawaQin/Potential.lean) 中调用。散度相关模块先从源码构建，其余使用[官方发布缓存](https://github.com/qinz1yang/differential-geometry/releases/tag/v1.0.0)。四个分片全部比对 SHA-256，保留已有源码构建产物。Poisson 目标的 Lake 构建通过，两项外部端点也单独按完整类型调用，公理集合与本项目相同。

多入口同时交给自带 `leanchecker` 时曾在加载中收到信号 11。已改用 Lean 自身的 `Lean.Replay` 接口。项目内核重放与外部模块重放分开，前者把外部模块作为已有导入，但会遍历证明的全部传递公理。当前报告未将外部库整条导入链的重放计入本地模块数。

## 如何复算

先按[主包说明](../README.md)构建、测试并复核主包，再按[扩展说明](../QinBridge/README.md)操作。独立脚本读取各自的 `.lake/audit` 输出。两次分开的内核重放可在 QinBridge 下运行。

```sh
export LEAN_NUM_THREADS=1
lake env lean -j1 -s65536 -DwarningAsError=true --run ../scripts/ReplayImports.lean --project-only LeanWorkspace.KAWA KAWANegative KawaQin
lake env lean -j1 -s65536 -DwarningAsError=true --run ../scripts/ReplayImports.lean DifferentialGeometry.Analysis.Elliptic.Poisson DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.CompactSupport DifferentialGeometry.Analysis.Calculus.Trace
```

[清单生成脚本](../scripts/catalog.py)从进度表生成 Markdown，检查依赖表、声明名及链接行号范围。编译与公理检查不自动判定论文陈述的解释。连通约定、体积归一化和缺失的数学前提仍由逐项审阅单独记录。
