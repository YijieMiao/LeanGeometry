# Source and change record

The principal reference is [Valentino Tosatti, *KAWA lecture notes on the Kähler-Ricci flow*, v5](https://arxiv.org/pdf/1508.04823v5#page=23), §3.5, pp. 23–26. See the [application and reproduction guide](../README.md). The paper and the ports have different authors. Their source versions are recorded separately.

## External Lean sources

* [Will (Ziang) Li, RiemannDynamics](https://github.com/will1491/RiemannDynamics/tree/b3fa37cc0f18a23ea66b654ea3f73eb472129010), commit `b3fa37cc0f18a23ea66b654ea3f73eb472129010`, [Apache 2.0](RiemannDynamics/LICENSE). The selected tree contains 41 files. The original [trichotomy](https://github.com/will1491/RiemannDynamics/blob/b3fa37cc0f18a23ea66b654ea3f73eb472129010/RiemannDynamics/Uniformization/Trichotomy.lean#L180) concerns a simply connected Riemann surface.
* [RMT4, Vincent Beffara, in the version used by the uniformization project](https://github.com/will1491/RMT4/tree/7e092cd5e347a1ee01afb165dd6ab043082e0f4d), commit `7e092cd5e347a1ee01afb165dd6ab043082e0f4d`, [authors](RMT4/AUTHORS), [Apache 2.0](RMT4/LICENSE). Eleven source modules supply the plane Riemann mapping theorem.
* The build uses the LeanGeometry pin for Lean 4.36.0 and Mathlib. The [file record](vendor.tsv) gives upstream and delivered digests. Each external module was adapted or marked as part of the port. The bundled sources compile in the recorded environment without importing prebuilt objects from those two projects.

## Changes and scope

The compatibility work updates imports, changed theorem names, rewrite directions, neighborhood and continuity arguments, noncomputable annotations, local type annotations and elaboration limits. `gridLast` retains its structural recursion and definitional equations. The noncomputable marking suppresses a compiler-only execution companion. No mathematical hypothesis on the Green functions or the trichotomy has been added.

[PathCover](RiemannDynamics/Uniformization/Perron/PathCover.lean) uses a smaller import set for paths and complex manifolds. [CoverCountable](RiemannDynamics/Uniformization/CoverCountable.lean) works for any compact Hausdorff second-countable scalar-charted surface. [GenusSurface.Basic](RiemannDynamics/Surface/GenusSurface/Basic.lean) keeps the topological polygon quotient and the vertex data needed for winding numbers. It does not prescribe the complex structure of the original curve.

[UniPlaneAffine](UniPlaneAffine.lean) adapts the injective entire function result from QC/MRMT/Uniqueness. [UniPlaneDeck](UniPlaneDeck.lean), [UniPlanePeriods](UniPlanePeriods.lean) and [UniNoPlane](UniNoPlane.lean) adapt the indicated parts of Uniformization/Fuchsian and Uniformization/GenusHyperbolic. These extracts are covered by the same Apache 2.0 notice. The genus obstruction is transported by a homeomorphism and applies to arbitrary complex charts on the original surface.

For the blowup, [Buchdahl, *On compact Kähler surfaces*, Corollary 15](https://www.numdam.org/articles/10.5802/aif.1674/) was consulted for the cone criterion cited in the lecture. [RuledCriterion](../examples/RuledCriterion.lean) and its dependencies give a direct proof using the two restrictions and an explicit Kähler representative. No general cone criterion is assumed.
