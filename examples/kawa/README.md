# KAWA research clients

[Lecture and source index](Index.md) · [Progress and hypotheses](progress.tsv) · [Combined import test](validation/glue/AllRoots.lean) · [Library checklist](../../papers/Tosatti-KAWA/docs/Checklist.md)

These are supplementary Lean proofs and standalone clients of the
[LeanGeometry library revision](https://github.com/YijieMiao/LeanGeometry/commit/cb01426a7eb3a0a23833f3abf41af84715bd6d94)
for [Tosatti, KAWA lecture notes, v5](https://arxiv.org/pdf/1508.04823v5).
They have a separate build and a cumulative ledger. The library's default
imports, Lake targets, dependency versions and test driver stay unchanged.
The counts below include the library results. Count each lecture item once.

| Scope | Original claim proved | Definition | Counterexample and correction | Partial | Incomplete |
| --- | ---: | ---: | ---: | ---: | ---: |
| 52 numbered claims requiring proof | 24 | 0 | 1 | 10 | 17 |
| 275 tracked items | 76 | 25 | 6 | 52 | 116 |

These counts describe the research ledger. Independent acceptance of the
complete package, author confirmation and upstream CI remain pending.
Theorem 4.9 is partial.

## Mathematical entry points

- For Theorem 3.5 see [short-time existence](supplement/ShortTime.lean#L32).
  For Theorem 3.11 see [local derivative estimates](supplement/LocalEstimates.lean#L57).
  [Metric and potential estimates](supplement/TimeApplication.lean#L24) feed
  into the [maximal flow statement](supplement/MaximalTime.lean#L65).
- The [examples](examples/KAWAExamples.lean) and
  [uniformization](uniformization/KAWASection35.lean) layers support
  Examples 3.12–3.16. See the [individual applications](validation/individual/).
- [Finite time limits](finite/KAWASection4.lean), [null loci](null/KAWANull.lean),
  [regularization](reg/KAWARegular.lean), [mass estimates](mass/KAWAMass.lean)
  and the [Yau estimates](yau/KAWAYau.lean) lead into the
  [elliptic layer](ell/KAWAElliptic.lean).
- For [Tosatti's volume equation](https://arxiv.org/pdf/1505.02124v3#page=1),
  [openness](ell/EOpen.lean), [compactness](ell/ELimit.lean),
  [smooth regularity](ell/ERegularity.lean) and the [continuity path](ell/ESmoothPath.lean)
  give [normalized_volume](ell/EYau.lean#L50) on connected compact Kähler
  manifolds of positive complex dimension with the stated integral condition.
  [KAWA.Elliptic.ratio_realization](ell/EYau.lean#L59) discharges the
  volume-solver premise of the earlier mass argument. See the
  [public client](validation/ell/PublicEYauClient.lean) for the hypotheses and use.
- [Locus](locus/KAWALocus.lean), [poles](poles/KAWAPoles.lean) and
  [gluing](glue/KAWAGlue.lean) treat parts of
  [Collins–Tosatti](https://arxiv.org/pdf/1304.5216v5).
  [Compact selection](glue/ECompactPoles.lean) uses available local candidates.
  [The finite reduction](validation/selection/FiniteReduction.lean)
  still takes geometric inputs. General resolutions, the requisite currents
  with analytic singularities, global selection away from the null locus
  and the reverse inclusion remain open in the general argument.
  See the [scope test](validation/compat/SolverScope.lean).

## Build from the repository root

Start with a clean checkout of this revision, Python 3.11 or later, Bash,
Lean 4.36.0 and the dependencies pinned in the root Lake manifest.
Use the repository's usual Mathlib cache preparation. Keep the default
set of compiled Qin modules. Extra objects under the vendor build can
change the heat import closure and trigger the manifest check.

```sh
lake build --wfail
lake test --wfail
lake test
EX_JOBS=2 HJOBS=2 bash examples/kawa/check.sh
```

[check.sh](check.sh) builds the library and test targets, runs
[RootAudit](validation/RootAudit.lean) on 81 library and 72 test modules,
then builds the twelve layers in order in a new temporary directory.
The first line gives the location of its build products and logs. The
script unsets the resume options. It runs the scope tests last. The
[combined import test](validation/glue/AllRoots.lean) checks 188 targets.
The [existing replay driver](../../scripts/kawa/README.md) is used from
the finite-time layer onwards and for the scope tests. The three earlier
replay lists are [flow](time-kernel-modules.txt), [models](examples/kernel-modules.txt)
and [uniformization](uniformization/kernel-modules.txt).

The original twelve layer inventories contain 979 non-audit modules.
The archived kernel checks excluded the generated partial runtime helper
`KAWA.RealChart.covariantJet._unsafe_rec` and the generated unsafe
`KAWA.RegularPiece.ctorIdx._impl`. The proof audits allow only
`propext`, `Classical.choice` and `Quot.sound`. Object replay and
clean-room recompilation are distinct checks. This research snapshot
has been compared with the compiled sources and checked with existing
dependencies. Full isolated rebuild and package reports for this Git
revision remain pending. The research branch is for reuse and review.

## Source and adaptation notes

The client collection contains 1,029 Lean files in the twelve layers,
196 validation sources and [one additional Section 4 client](reviews/section4/clients/IndependentKAWASection4Client.lean).
Five Qin compatibility sources are supplied separately. The earlier base
references in [OpenFirst](supplement/OpenFirst.lean) and
[OpenEvolution](supplement/OpenEvolution.lean) refer to a research checkout
extending `9e547bf3`. Use the library revision linked above for the Calabi
modules. Some clients depend on exact private names in that revision.

- [Uniformization sources and changes](uniformization/SOURCES.md) records
  the two pinned projects, licenses, modifications and file hashes.
  The original project descriptions are preserved for
  [RiemannDynamics](uniformization/RiemannDynamics/UPSTREAM-README.md)
  and [RMT4](uniformization/RMT4/UPSTREAM-README.md).
- [Qin's differential geometry project](../../external/differential-geometry/UPSTREAM.md)
  supplies the extra [flow modules](supplement/modules.txt), [heat inputs](yau/heat-inputs.tsv)
  and the higher regularity imports. Retain its
  [license](../../external/differential-geometry/LICENSE) and
  [notice](../../external/differential-geometry/NOTICE).
  The [five annotated files](yau/heatAdapt/DifferentialGeometry/) use the
  existing renamed alternatization and pullback maps and resolve a
  tangent-space instance. The heat builder checks the original and
  selected file digests before compilation. It leaves the vendor tree intact.
