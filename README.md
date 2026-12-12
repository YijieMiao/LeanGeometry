# LeanGeometry

LeanGeometry 使用 Lean 4 形式化几何分析文献。公共入口提供 Huisken（1990）定理 3.1 和推论 3.2、Mathlib 与 Qin 的度量和联络，以及 TauCeti 的曲线能量第一变分、OpenGA 的参数化曲面质量、Scott 的 Brunn–Minkowski 与高斯 Poincaré 不等式。[研究进度](docs/research-progress.md)

另有独立的 [Tosatti · KAWA 讲义形式化](papers/Tosatti-KAWA/)，使用 Lean 4.36.0。请在子目录中构建，逐项证明状态见[清单](papers/Tosatti-KAWA/docs/Checklist.md)。

## 构建与测试

在装有 Git、Python 3 和 Elan 的终端进入仓库根目录。Elan 选择 Lean 4.35.0。Lake 获取固定提交的上游库。Qin 和 OpenGA 的选定旧式模块由仓内构建规则从官方 Git 对象生成。[工具链](lean-toolchain) · [Lake 配置](lakefile.toml) · [依赖锁文件](lake-manifest.json)

```sh
lake exe cache get
lake build --wfail
lake test --wfail
```

第一条命令获取或复用 Mathlib 官方预编译缓存。第二条编译项目库，并把警告视为失败。第三条从公共入口检查本地样例、上游定理的实际调用和证明依赖。

## 从公共入口使用几何定理

在另一个 Lake 项目中使用本库时，令该项目的 `lean-toolchain` 采用同一版 Lean，在其 `lakefile.toml` 加入下面的依赖。将 `rev` 替换为所用 LeanGeometry 版本的完整 Git 提交（在对应 checkout 中可用 `git rev-parse HEAD` 读取），然后执行 `lake update LeanGeometry`。Lake 会从 LeanGeometry 的锁解析官方源码和仓内适配包。

```toml
[[require]]
name = "LeanGeometry"
git = "https://github.com/FilSid/LeanGeometry.git"
rev = "<LeanGeometry 的完整提交 SHA>"
```

在下游 Lean 文件中导入 `LeanGeometry` 后，可以沿用上游的类型、实例和定理名。例如，Qin 保证切向量的度量平方非负，可直接将这个证明交给 Mathlib 的平方根引理。

```lean
module

import LeanGeometry

open scoped Manifold ContDiff

example {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    (Real.sqrt (g.inner x v v)) ^ 2 = g.inner x v v :=
  Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g x v)
```

只需要度量时可写 `import LeanGeometry.Imports.Riemannian`。联络的主题入口为 `LeanGeometry.Imports.Bundles`。对平凡丛上的截面 `σ`，在点 `x` 和方向 `v` 上用 `rw [CovariantDerivative.trivial_apply]` 可化为 `mvfderiv (I := I) σ x v`。参数面积和 Brunn–Minkowski 可从 `LeanGeometry.Imports.GMT` 取得，高斯加权能量估计可从 `LeanGeometry.Imports.PDE` 取得。运行 `lake env lean test/LeanGeometryTests.lean` 可检查各入口及 Huisken 已冻结的应用。[接口测试](test/LeanGeometryTests.lean) · [声明与假设索引](docs/knowledge-map.md)

## 仓库结构

| 路径 | 用途 |
| --- | --- |
| [LeanGeometry.lean](LeanGeometry.lean) | 库的公共导入入口 |
| [LeanGeometry/](LeanGeometry/) | 按主题组织的定义、引理和证明 |
| [compat/qin/](compat/qin/) · [compat/openga/](compat/openga/) | 从固定 Git 对象准备旧式模块的构建规则，保留各库的来源和许可证。 |
| [test/](test/) | 由 `lake test` 编译的公共接口测试 |
| [docs/architecture.md](docs/architecture.md) | 当前导入图、版本选择和验证命令 |
| [docs/knowledge-map.md](docs/knowledge-map.md) · [docs/upstreams.json](docs/upstreams.json) | 按数学主题或固定版本查找声明与复用证据 |
| [docs/research-progress.md](docs/research-progress.md) | 文献定位、陈述审计、证明状态与待办事项 |
| [.agents/skills/](.agents/skills/) | 随仓库版本控制的 12 个 LeanAutoformalizationSkills |
| [.github/workflows/lean.yml](.github/workflows/lean.yml) | Pull Request 和 `main` 推送上的自动验证 |

从项目根目录打开 Codex 即可使用 `$lean-workflow`。Skills 辅助脚本需要 Python 3.10 或以上版本，可用 `python3 .agents/scripts/verify_repository.py` 检查安装目录、元数据与本地链接。研究协作流程和第三方许可证均随仓库提供。[协作规范](AGENTS.md) · [Skills 索引](.agents/INDEX.md) · [来源及署名](.agents/UPSTREAM.md)
