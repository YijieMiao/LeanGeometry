# Qin 依赖的分段内核复核

此目录用于复核 KAWA 用到的 Qin 依赖。完整入口以项目锁定的 [Qin 提交](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) 和 Lean 4.36.0 为准。运行需要 Python 3.9 以上版本、Git、已构建的 QinBridge，以及工具链自带的 `src/lean/Lean/Replay.lean`。脚本使用 Python 标准库。临时编译输出放在系统临时目录，结束时自动清理。

## 运行

从本论文的 `QinBridge` 目录运行。准备好 Lake 依赖和编译文件后，下列命令先检查整个公理闭包，再从首个模块开始重放。

```sh
lake env python3 ../scripts/ExternalReplay/verify.py
```

分段运行时先检查全量公理，再用闭区间指定各段。每个区间只验证自身声明，区间外的前置依赖按编译结果导入。若进程意外中断，从上次确认成功的模块之后恢复。要覆盖全库，所选区间应覆盖第 1 至第 1383 项。

```sh
lake env python3 ../scripts/ExternalReplay/verify.py --audit-only
lake env python3 ../scripts/ExternalReplay/verify.py --replay-only --start 1 --end 760
lake env python3 ../scripts/ExternalReplay/verify.py --replay-only --start 761 --end 770
lake env python3 ../scripts/ExternalReplay/verify.py --replay-only --start 771 --end 1383
```

用 `--inventory-only --verbose` 查看完整顺序、各模块声明数和排除的编译辅助项。用 `--source-only 770` 单独重编某个模块并比较证明项。`--verbose` 也可用于分段命令，逐模块打印成功标记。默认源码和 Git 树位于 `.lake/packages/DifferentialGeometry`。可用 `--qin` 指定其他源码目录，或用 `--git-tree` 指定包含锁定提交的另一个 Git 仓库。编译文件由当前 Lake 环境的 `LEAN_PATH` 提供。

## 核验方法

1. 从 Poisson、紧支集散度定理及迹公式的已编译模块出发，复用 [ReplayImports.lean](../ReplayImports.lean) 读取导入图及私有声明。将 1,383 份上游源码的 Git blob 标识逐个对照锁定提交。
2. 枚举全部安全声明，比较同名记录的完整 `ConstantInfo`，只允许完全相同的重复定理记录。传递遍历包括私有辅助引理和外部依赖，只允许 `propext`、`Classical.choice`、`Quot.sound`。Lean 的重放语义排除 unsafe 和 partial 记录，本次均为编译器生成的 `ctorIdx._impl` 和 `_unsafe_rec`。
3. 在临时目录组装 [Driver.lean.in](Driver.lean.in) 与当前工具链的重放实现。只调整命名空间、入口名称和每个声明的原始心跳上限，将无界预算改为 35,000,000。验证仍调用 Lean 的 `addDeclCore`。若已加载环境含待重放模块，检查立即失败。
4. 仅遇到内核确定性心跳超限时，对整个模块启用警告即错误并从源码重新编译。读取新旧两份编译文件的公开、服务器和私有数据，依据声明名对照全部 `ConstantInfo`，包括定理证明项。任何差异、丢失的声明、新公理或其他编译错误都会终止程序。成功后继续下一个模块。最终分别报告直接内核重放和独立源码核验的数量。

## 已保存的结果

[精简日志](results.log) 汇总了锁定版本的实际复核。最初的 `leanchecker` 多入口命令在加载时遇到 SIGSEGV。随后单进程无界重放通过第 760 个检查点，在下一组大证明上耗时过长并持续增加内存压力，因此停止该进程。第 761 至第 1383 项采用有界分段重放。八个超限模块均已独立从源码重编，并核对所有证明项相同。

这一记录分开统计两种验证方式。若从第一项开始全部使用有界策略，触发独立源码重编的模块数可能不同。项目本身的声明另由父目录的 `ReplayImports.lean --project-only` 核验。
