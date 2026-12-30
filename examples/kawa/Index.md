# KAWA cumulative source index

[Scope and verification](README.md) · [Statements, prerequisites and remaining hypotheses](progress.tsv) · [Tosatti v5](https://arxiv.org/pdf/1508.04823v5)

The page numbers follow the lecture. A partial item can have several proved components. Each link opens the declaration used for that component.

## U1.preserve · Step · [p. 2](https://arxiv.org/pdf/1508.04823v5#page=2)

Incomplete

## U1.flow · Definition · [p. 2](https://arxiv.org/pdf/1508.04823v5#page=2)

Definition implemented

- [`KAWA.SolvesKRF`](../../LeanGeometry/KahlerRicciFlow/FlowInterval.lean#L52)
- [`KAWA.solvesKRF_iff`](../../LeanGeometry/KahlerRicciFlow/FlowInterval.lean#L58)
- [`KAWA.IsKahlerRicciFlow`](../../LeanGeometry/KahlerRicciFlow/FlowEquation.lean#L30)
- [`KAWA.IsKahlerRicciFlowOn`](../../LeanGeometry/KahlerRicciFlow/FlowClass.lean#L90)

## U2.metric · Definition · [p. 3–4](https://arxiv.org/pdf/1508.04823v5#page=3)

Definition implemented

- [`KAWA.closedForms`](../../LeanGeometry/Geometry/Complex/ClosedForms.lean#L34)
- [`KAWA.IsKahler`](../../LeanGeometry/Geometry/Kahler/PositiveForms.lean#L124)
- [`KAWA.isKahler_iff_coordinate_wedge`](../../LeanGeometry/Geometry/Kahler/PositiveForms.lean#L190)
- [`KAWA.isKahler_iff_posDef`](../../LeanGeometry/Geometry/Kahler/PositiveForms.lean#L176)
- [`KAWA.KahlerMetric`](../../LeanGeometry/Geometry/Kahler/KahlerCoordinates.lean#L25)

## U2.class · Definition · [p. 4](https://arxiv.org/pdf/1508.04823v5#page=4)

Definition implemented

- [`KAWA.ddC`](../../LeanGeometry/Geometry/Kahler/GlobalPotential.lean#L136)
- [`KAWA.H11`](../../LeanGeometry/Geometry/Kahler/KahlerClass.lean#L26)
- [`KAWA.classOf`](../../LeanGeometry/Geometry/Kahler/KahlerClass.lean#L29)
- [`KAWA.class_eq_iff`](../../LeanGeometry/Geometry/Kahler/KahlerClass.lean#L33)

## 2.1 · Lemma · [p. 4](https://arxiv.org/pdf/1508.04823v5#page=4)

Counterexample and correction proved

- [`KAWA.IsExactForm`](../../LeanGeometry/Geometry/Complex/ExactForms.lean#L116)
- [`KAWA.isExactForm_ddC`](../../LeanGeometry/Geometry/Complex/ExactForms.lean#L365)
- [`KAWA.h11ToDeRham_injective_iff`](../../LeanGeometry/Geometry/Complex/ExactForms.lean#L428)
- [`KAWA.potential_unique_on_component`](../../LeanGeometry/Geometry/Kahler/Pluriharmonic.lean#L174)
- [`KAWA.potential_unique_iff_preconnected`](../../LeanGeometry/Geometry/Kahler/Pluriharmonic.lean#L246)
- [`KAWA.potential_nonunique_of_not_preconnected`](../../LeanGeometry/Geometry/Kahler/Pluriharmonic.lean#L218)
- [`KAWA.integral_metricTrace_exact`](../../LeanGeometry/Geometry/Kahler/Stokes.lean#L39)
- [`KAWA.exact_primitive_eq_zero`](../../LeanGeometry/Geometry/Kahler/Stokes.lean#L56)
- [`KAWA.exact_poisson_iff_ddC`](../../LeanGeometry/Geometry/Kahler/Stokes.lean#L47)
- [`KAWA.divergenceG_gradG_eq_twice_complexLaplacian`](../../LeanGeometry/Bridges/Kahler/Gradient.lean#L54)
- [`KAWA.real_poisson_iff_potential`](../../LeanGeometry/Bridges/Kahler/Poisson.lean#L33)
- [`KAWA.exact_zero_dimensional`](../../LeanGeometry/Geometry/Kahler/Stokes.lean#L62)
- [`KAWA.exists_ddC_of_connected`](../../LeanGeometry/Geometry/Kahler/ComponentPotential.lean#L218)
- [`KAWA.connected_exact_potential`](../../LeanGeometry/Geometry/Kahler/Potential.lean#L25)
- [`KAWA.exists_exact_potential`](../../LeanGeometry/Geometry/Kahler/Potential.lean#L38)
- [`KAWA.ddbar_lemma`](../../LeanGeometry/Geometry/Kahler/Potential.lean#L52)
- [`KAWA.ddbar_lemma_on_components`](../../LeanGeometry/Geometry/Kahler/Potential.lean#L45)
- [`KAWA.ddbar_lemma_iff_preconnected`](../../LeanGeometry/Geometry/Kahler/Potential.lean#L60)
- [`KAWA.isExactForm_iff_exists_ddC`](../../LeanGeometry/Geometry/Kahler/Potential.lean#L75)
- [`KAWA.ddbar_two_point_counterexample`](../../LeanGeometry/Geometry/Kahler/Disconnected.lean#L52)
- [`KAWA.ddbar_disjoint_union_counterexample`](../../LeanGeometry/Geometry/Kahler/Disconnected.lean#L119)

## U2.finite · Step · [p. 4](https://arxiv.org/pdf/1508.04823v5#page=4)

Partial

- [`KAWA.h11ToDeRham`](../../LeanGeometry/Geometry/Complex/ExactForms.lean#L397)
- [`KAWA.h11ToDeRham_eq_zero_iff`](../../LeanGeometry/Geometry/Complex/ExactForms.lean#L408)
- [`KAWA.h11ToDeRham_injective_iff`](../../LeanGeometry/Geometry/Complex/ExactForms.lean#L428)
- [`KAWA.h11ToDeRham_injective`](../../LeanGeometry/Geometry/Kahler/Potential.lean#L85)

## U2.cone · Definition · [p. 4](https://arxiv.org/pdf/1508.04823v5#page=4)

Definition implemented

- [`KAWA.kahlerCone`](../../LeanGeometry/Geometry/Kahler/KahlerClass.lean#L41)
- [`KAWA.mem_kahlerCone_iff`](../../LeanGeometry/Geometry/Kahler/KahlerClass.lean#L50)

## U2.convex · Step · [p. 4](https://arxiv.org/pdf/1508.04823v5#page=4)

Original claim proved

- [`KAWA.IsKahler.convex`](../../LeanGeometry/Geometry/Kahler/PositiveForms.lean#L215)
- [`KAWA.IsKahler.smul`](../../LeanGeometry/Geometry/Kahler/PositiveForms.lean#L211)
- [`KAWA.kahlerCone`](../../LeanGeometry/Geometry/Kahler/KahlerClass.lean#L41)

## U2.open · Step · [p. 4–5](https://arxiv.org/pdf/1508.04823v5#page=4)

Original claim proved

- [`KAWA.isOpen_IsKahler`](../../LeanGeometry/Geometry/Kahler/FormOpen.lean#L51)
- [`KAWA.isOpen_kahlerCone`](../../LeanGeometry/Geometry/Kahler/Nef.lean#L37)
- [`KAWA.moduleTopology_eq_finite`](../../LeanGeometry/Geometry/Kahler/Nef.lean#L20)

## U2.pointed · Step · [p. 5](https://arxiv.org/pdf/1508.04823v5#page=5)

Counterexample and correction proved

- [`KAWA.zero_dimensional_witness`](../../LeanGeometry/Geometry/Kahler/Boundary.lean#L12)
- [`KAWA.kahlerCone_disjoint_neg_iff`](../../LeanGeometry/Geometry/Kahler/KahlerClass.lean#L94)

## U2.nef · Definition · [p. 5](https://arxiv.org/pdf/1508.04823v5#page=5)

Definition implemented

- [`KAWA.IsNef`](../../LeanGeometry/Geometry/Kahler/Nef.lean#L44)
- [`KAWA.moduleTopology_eq_finite`](../../LeanGeometry/Geometry/Kahler/Nef.lean#L20)

## 2.2 · Lemma · [p. 5](https://arxiv.org/pdf/1508.04823v5#page=5)

Original claim proved

- [`KAWA.nef_iff`](../../LeanGeometry/Geometry/Kahler/Nef.lean#L48)
- [`KAWA.mem_kahlerCone_iff`](../../LeanGeometry/Geometry/Kahler/KahlerClass.lean#L50)

## 2.3 · Corollary · [p. 5](https://arxiv.org/pdf/1508.04823v5#page=5)

Original claim proved

- [`KAWA.nef_add_kahler`](../../LeanGeometry/Geometry/Kahler/Nef.lean#L62)

## U2.big · Definition · [p. 6](https://arxiv.org/pdf/1508.04823v5#page=6)

Definition implemented

- [`KAWA.topSelfIntersection`](../../LeanGeometry/Geometry/Kahler/NefAndBig.lean#L24)
- [`KAWA.topSelfIntersection_independent`](../../LeanGeometry/Geometry/Kahler/NefAndBig.lean#L31)
- [`KAWA.IsNefAndBig`](../../LeanGeometry/Geometry/Kahler/NefAndBig.lean#L36)
- [`KAWA.isNefAndBig_iff`](../../LeanGeometry/Geometry/Kahler/NefAndBig.lean#L45)
- [`KAWA.isNefAndBig_independent`](../../LeanGeometry/Geometry/Kahler/NefAndBig.lean#L39)
- [`KAWA.nef_topSelfIntersection_nonneg`](../../LeanGeometry/Geometry/Kahler/NefAndBig.lean#L49)

## U2.chern · Definition · [p. 6](https://arxiv.org/pdf/1508.04823v5#page=6)

Partial

- [`KAWA.chernSymbol`](../../LeanGeometry/Geometry/Kahler/ChernCurvature.lean#L26)
- [`KAWA.chernSymbol_coordinates`](../../LeanGeometry/Geometry/Kahler/ChernCurvature.lean#L45)
- [`KAWA.KahlerMetric.chernSymbol_coordinates`](../../LeanGeometry/Geometry/Kahler/KahlerCoordinates.lean#L149)
- [`KAWA.KahlerMetric.partialZ_eq`](../../LeanGeometry/Geometry/Kahler/KahlerCoordinates.lean#L59)

## U2.symmetry · Step · [p. 6](https://arxiv.org/pdf/1508.04823v5#page=6)

Original claim proved

- [`KAWA.metricMatrix_wirtinger_symm`](../../LeanGeometry/Geometry/Kahler/ChernSymmetry.lean#L108)
- [`KAWA.chernSymbol_symm`](../../LeanGeometry/Geometry/Kahler/ChernSymmetry.lean#L130)
- [`KAWA.loweredCurvature_symm`](../../LeanGeometry/Geometry/Kahler/ChernSymmetry.lean#L148)

## U2.curvature · Definition · [p. 6](https://arxiv.org/pdf/1508.04823v5#page=6)

Definition implemented

- [`KAWA.chernCurvature`](../../LeanGeometry/Geometry/Kahler/ChernCurvature.lean#L31)
- [`KAWA.chernCurvature_coordinates`](../../LeanGeometry/Geometry/Kahler/RicciContraction.lean#L34)
- [`KAWA.loweredCurvature_coordinates`](../../LeanGeometry/Geometry/Kahler/ChernCurvature.lean#L53)
- [`KAWA.KahlerMetric.chernCurvature_coordinates`](../../LeanGeometry/Geometry/Kahler/KahlerCoordinates.lean#L162)
- [`KAWA.KahlerMetric.loweredCurvature_coordinates`](../../LeanGeometry/Geometry/Kahler/KahlerCoordinates.lean#L169)

## U2.curvatureFormula · Step · [p. 6](https://arxiv.org/pdf/1508.04823v5#page=6)

Original claim proved

- [`KAWA.loweredCurvature_product`](../../LeanGeometry/Geometry/Kahler/LoweredCurvature.lean#L49)
- [`KAWA.loweredCurvature_formula`](../../LeanGeometry/Geometry/Kahler/LoweredCurvature.lean#L64)

## U2.bisectional · Definition · [p. 6](https://arxiv.org/pdf/1508.04823v5#page=6)

Definition implemented

- [`KAWA.loweredCurvature_adjoint`](../../LeanGeometry/Geometry/Kahler/Bisectional.lean#L35)
- [`KAWA.curvatureComponents_hermitian`](../../LeanGeometry/Geometry/Kahler/Bisectional.lean#L60)
- [`KAWA.bisectionalCurvature`](../../LeanGeometry/Geometry/Kahler/Bisectional.lean#L67)
- [`KAWA.bisectionalCurvature_apply`](../../LeanGeometry/Geometry/Kahler/Bisectional.lean#L72)
- [`KAWA.bisectionalCurvature_change`](../../LeanGeometry/Geometry/Kahler/BisectionalChange.lean#L37)

## U2.ricTensor · Definition · [p. 6](https://arxiv.org/pdf/1508.04823v5#page=6)

Definition implemented

- [`KAWA.ricciTensor`](../../LeanGeometry/Geometry/Kahler/ChernCurvature.lean#L41)
- [`KAWA.ricciTensor_contraction`](../../LeanGeometry/Geometry/Kahler/ChernCurvature.lean#L59)
- [`KAWA.ricciTensor_trace`](../../LeanGeometry/Geometry/Kahler/ChernCurvature.lean#L69)
- [`KAWA.KahlerMetric.ricciTensor_contraction`](../../LeanGeometry/Geometry/Kahler/KahlerCoordinates.lean#L174)

## U2.ricFormula · Step · [p. 6](https://arxiv.org/pdf/1508.04823v5#page=6)

Original claim proved

- [`KAWA.fderiv_det_apply`](../../LeanGeometry/Analysis/Matrix/JacobiDet.lean#L57)
- [`KAWA.metricMatrix_log_det_fderiv`](../../LeanGeometry/Geometry/Kahler/MetricLogDerivative.lean#L80)
- [`KAWA.chernSymbol_trace`](../../LeanGeometry/Geometry/Kahler/RicciContraction.lean#L41)
- [`KAWA.ricciTensor_log_det`](../../LeanGeometry/Geometry/Kahler/RicciContraction.lean#L66)
- [`KAWA.KahlerMetric.ricciTensor_log_det`](../../LeanGeometry/Geometry/Kahler/KahlerCoordinates.lean#L180)

## U2.scalar · Definition · [p. 6](https://arxiv.org/pdf/1508.04823v5#page=6)

Definition implemented

- [`KAWA.scalarCurvature`](../../LeanGeometry/Geometry/Kahler/RicciContraction.lean#L90)
- [`KAWA.scalarCurvature_coordinates`](../../LeanGeometry/Geometry/Kahler/RicciContraction.lean#L94)
- [`KAWA.KahlerMetric.scalarCurvature_coordinates`](../../LeanGeometry/Geometry/Kahler/KahlerCoordinates.lean#L216)

## U2.ricci · Definition · [p. 6](https://arxiv.org/pdf/1508.04823v5#page=6)

Definition implemented

- [`KAWA.ricciForm`](../../LeanGeometry/Geometry/Kahler/FirstChern.lean#L32)
- [`KAWA.ricciForm_apply`](../../LeanGeometry/Geometry/Kahler/FirstChern.lean#L35)
- [`KAWA.ricciForm_matrix`](../../LeanGeometry/Geometry/Kahler/RicciContraction.lean#L75)
- [`KAWA.ricciForm_curvature_eval`](../../LeanGeometry/Geometry/Kahler/RicciContraction.lean#L82)
- [`KAWA.KahlerMetric.ricciForm_matrix`](../../LeanGeometry/Geometry/Kahler/KahlerCoordinates.lean#L189)

## U2.ricDiff · Step · [p. 6–7](https://arxiv.org/pdf/1508.04823v5#page=6)

Original claim proved

- [`KAWA.ricciForm_sub`](../../LeanGeometry/Geometry/Kahler/FirstChern.lean#L47)
- [`KAWA.kahlerVolume_log_ratio`](../../LeanGeometry/Geometry/Kahler/KahlerVolume.lean#L70)
- [`KAWA.volumeLogRatio_chart`](../../LeanGeometry/Geometry/Kahler/Volume.lean#L88)
- [`KAWA.kahlerVolume_exterior`](../../LeanGeometry/Geometry/Complex/ExteriorWedge.lean#L124)

## U2.c1 · Definition · [p. 7](https://arxiv.org/pdf/1508.04823v5#page=7)

Definition implemented

- [`KAWA.firstChernClass`](../../LeanGeometry/Geometry/Kahler/FirstChern.lean#L53)
- [`KAWA.firstChernClass_eq`](../../LeanGeometry/Geometry/Kahler/FirstChern.lean#L56)

## U2.canonical · Definition · [p. 7](https://arxiv.org/pdf/1508.04823v5#page=7)

Incomplete

## U2.dualChern · Step · [p. 7](https://arxiv.org/pdf/1508.04823v5#page=7)

Incomplete

## U2.volumeRic · Definition · [p. 7](https://arxiv.org/pdf/1508.04823v5#page=7)

Definition implemented

- [`KAWA.positiveVolumeEquivTopForm`](../../LeanGeometry/Geometry/Complex/VolumeFrame.lean#L183)
- [`KAWA.topEval_change_iff`](../../LeanGeometry/Geometry/Complex/VolumeFrame.lean#L90)
- [`KAWA.ricciVolume`](../../LeanGeometry/Geometry/Kahler/VolumeRicci.lean#L90)
- [`KAWA.ricciVolume_apply`](../../LeanGeometry/Geometry/Kahler/VolumeRicci.lean#L93)
- [`KAWA.positiveVolumeMeasure`](../../LeanGeometry/Bridges/Kahler/VolumeRatio.lean#L130)
- [`KAWA.positiveVolumeMeasure_independent`](../../LeanGeometry/Bridges/Kahler/VolumeRatio.lean#L142)
- [`KAWA.integral_positiveVolumeMeasure_eq_integral_realMetric`](../../LeanGeometry/Bridges/Kahler/VolumeRatio.lean#L207)

## U2.volumeClass · Step · [p. 7](https://arxiv.org/pdf/1508.04823v5#page=7)

Original claim proved

- [`KAWA.densityCurvature_mem`](../../LeanGeometry/Geometry/Kahler/VolumeRicci.lean#L68)
- [`KAWA.ricciVolume_class_eq`](../../LeanGeometry/Geometry/Kahler/VolumeRicci.lean#L129)
- [`KAWA.ricciVolume_class`](../../LeanGeometry/Geometry/Kahler/FirstChern.lean#L61)
- [`KAWA.kahlerVolume_exterior`](../../LeanGeometry/Geometry/Complex/ExteriorWedge.lean#L124)
- [`KAWA.ricciForm_apply`](../../LeanGeometry/Geometry/Kahler/FirstChern.lean#L35)

## U2.trace · Definition · [p. 7](https://arxiv.org/pdf/1508.04823v5#page=7)

Definition implemented

- [`KAWA.IsReal11`](../../LeanGeometry/Geometry/Kahler/MetricTrace.lean#L30)
- [`KAWA.realFormTrace`](../../LeanGeometry/Geometry/Kahler/MetricTrace.lean#L201)
- [`KAWA.realFormTrace_coordinates`](../../LeanGeometry/Geometry/Kahler/MetricTrace.lean#L224)
- [`KAWA.form_trace_change`](../../LeanGeometry/Geometry/Kahler/MetricTrace.lean#L158)

## U2.wedgeTrace · Step · [p. 7](https://arxiv.org/pdf/1508.04823v5#page=7)

Original claim proved

- [`KAWA.wedgeTrace`](../../LeanGeometry/Geometry/Complex/VolumeWedge.lean#L103)
- [`KAWA.wedgeTrace_exterior`](../../LeanGeometry/Geometry/Complex/ExteriorWedge.lean#L130)

## U2.laplacian · Definition · [p. 7](https://arxiv.org/pdf/1508.04823v5#page=7)

Definition implemented

- [`KAWA.complexLaplacian`](../../LeanGeometry/Geometry/Kahler/MetricTrace.lean#L267)
- [`KAWA.complexLaplacian_coordinates`](../../LeanGeometry/Geometry/Kahler/MetricTrace.lean#L280)
- [`KAWA.leviMatrix_eq_wirtinger_wirtingerBar`](../../LeanGeometry/Geometry/Complex/Wirtinger.lean#L180)

## U2.maximum · Step · [p. 7](https://arxiv.org/pdf/1508.04823v5#page=7)

Original claim proved

- [`KAWA.smooth_maximum`](../../LeanGeometry/Geometry/Complex/ChartMaximum.lean#L88)
- [`KAWA.complexLaplacian_maximum`](../../LeanGeometry/Geometry/Kahler/MetricTrace.lean#L290)
- [`KAWA.complexLaplacian_minimum`](../../LeanGeometry/Geometry/Kahler/MetricTrace.lean#L313)

## U2.gradient · Step · [p. 7](https://arxiv.org/pdf/1508.04823v5#page=7)

Original claim proved

- [`KAWA.gradientWedge_complex`](../../LeanGeometry/Geometry/Kahler/MetricGradient.lean#L83)
- [`KAWA.trace_gradientForm_eq_normSq`](../../LeanGeometry/Geometry/Kahler/MetricGradient.lean#L169)
- [`KAWA.gradientNormSq_coordinates`](../../LeanGeometry/Geometry/Kahler/MetricGradient.lean#L180)

## U2.norm · Definition · [p. 8](https://arxiv.org/pdf/1508.04823v5#page=8)

Partial

- [`KAWA.scalarCKNorm`](supplement/ScalarNormDef.lean#L50)
- [`KAWA.scalarMixedAt`](supplement/ScalarNormDef.lean#L39)
- [`KAWA.scalarMixedSize_eq`](supplement/ScalarNormDef.lean#L59)
- [`KAWA.scalarMixedSize_sq_eq_contraction`](supplement/ScalarNormDef.lean#L73)
- [`KAWA.scalarCKNorm_zero`](supplement/ScalarNormBasic.lean#L44)
- [`KAWA.OpenDomain.formCKNorm`](supplement/MixedCKNorm.lean#L55)

## U2.holder · Definition · [p. 8](https://arxiv.org/pdf/1508.04823v5#page=8)

Incomplete

## U2.analytic · Definition · [p. 8](https://arxiv.org/pdf/1508.04823v5#page=8)

Definition implemented

- [`KAWA.IsAnalyticSubvariety`](../../LeanGeometry/Geometry/Complex/AnalyticSet.lean#L19)
- [`KAWA.isAnalyticSubvariety_iff_open_domain`](../../LeanGeometry/Geometry/Complex/AnalyticEquivalence.lean#L59)
- [`KAWA.isAnalyticSubvariety_iff_allow_zero`](../../LeanGeometry/Geometry/Complex/AnalyticEquivalence.lean#L25)

## U2.regular · Definition · [p. 8](https://arxiv.org/pdf/1508.04823v5#page=8)

Partial

- [`KAWA.CT.RegularPatch`](reg/RRegular.lean#L42)
- [`KAWA.CT.regularPart`](reg/RRegular.lean#L55)
- [`KAWA.CT.patch_mem`](reg/RRegular.lean#L61)
- [`KAWA.CT.patch_immersion`](reg/RRegular.lean#L67)
- [`KAWA.CT.exists_regular_partition`](reg/RAtlas.lean#L22)

## U2.singular · Step · [p. 8](https://arxiv.org/pdf/1508.04823v5#page=8)

Partial

- [`KAWA.not_every_analytic_has_proper_locus`](../../LeanGeometry/Geometry/Complex/AnalyticEquivalence.lean#L101)
- [`KAWA.complement_ssubset_iff_nonempty`](../../LeanGeometry/Geometry/Complex/AnalyticEquivalence.lean#L108)

## U2.irreducible · Definition · [p. 8](https://arxiv.org/pdf/1508.04823v5#page=8)

Definition implemented

- [`KAWA.IsIrreducibleAnalyticSubvariety`](../../LeanGeometry/Geometry/Complex/Irreducible.lean#L12)
- [`KAWA.IsIrreducibleAnalyticSubvariety.empty`](../../LeanGeometry/Geometry/Complex/AnalyticOperations.lean#L190)

## U2.dimension · Definition · [p. 8](https://arxiv.org/pdf/1508.04823v5#page=8)

Partial

- [`KAWA.IsIrreducibleAnalyticSubvariety.isPreconnected`](../../LeanGeometry/Geometry/Complex/AnalyticOperations.lean#L231)

## U2.zeroDim · Step · [p. 8](https://arxiv.org/pdf/1508.04823v5#page=8)

Incomplete

## U2.lelong · Step · [p. 9](https://arxiv.org/pdf/1508.04823v5#page=9)

Partial

- [`KAWA.CT.paramTop`](reg/RJacobian.lean#L50)
- [`KAWA.CT.degree_comparison`](reg/RMultiplicity.lean#L77)
- [`KAWA.CT.regularIntegral`](reg/RIntrinsic.lean#L46)
- [`KAWA.CT.integral_every_partition`](reg/RIntrinsic.lean#L66)
- [`KAWA.CT.integral_on_resolution`](reg/RIntrinsic.lean#L55)
- [`KAWA.CT.regularIntegral_class`](reg/RIntrinsic.lean#L77)

## U2.stokes · Step · [p. 9](https://arxiv.org/pdf/1508.04823v5#page=9)

Partial

- [`KAWA.topPowerIntegral_add_exact`](../../LeanGeometry/Geometry/Kahler/TopPower.lean#L88)
- [`KAWA.topPowerIntegral_eq_of_class_eq`](../../LeanGeometry/Geometry/Kahler/TopPower.lean#L102)

## U2.volume · Step · [p. 9](https://arxiv.org/pdf/1508.04823v5#page=9)

Partial

- [`KAWA.topPowerIntegral_eq_volume`](../../LeanGeometry/Bridges/Kahler/TopPower.lean#L22)
- [`KAWA.topPowerIntegral_pos_of_mem`](../../LeanGeometry/Geometry/Kahler/VolumeRigidity.lean#L54)
- [`KAWA.integral_kahlerVolume_one`](../../LeanGeometry/Bridges/Kahler/TopPower.lean#L27)

## U2.nefPositive · Step · [p. 9](https://arxiv.org/pdf/1508.04823v5#page=9)

Partial

- [`KAWA.CT.nef_pull_nonnegative`](reg/RNef.lean#L60)
- [`KAWA.CT.regularIntegral_nef_nonnegative`](reg/RNef.lean#L83)

## U2.null · Definition · [p. 9](https://arxiv.org/pdf/1508.04823v5#page=9)

Partial

- [`KAWA.CT.integralNull`](reg/RNull.lean#L31)
- [`KAWA.CT.integralNull_class`](reg/RNull.lean#L59)

## U2.nullAnalytic · Step · [p. 9](https://arxiv.org/pdf/1508.04823v5#page=9)

Partial

- [`KAWA.CT.regularIntegral_self`](reg/RSelf.lean#L85)
- [`KAWA.CT.integralNull_of_zero`](reg/RFlow.lean#L31)
- [`KAWA.CT.flow_on_regular_complement`](reg/RNull.lean#L93)

## U2.kodaira · Definition · [p. 9](https://arxiv.org/pdf/1508.04823v5#page=9)

Incomplete

## U2.growth · Step · [p. 10](https://arxiv.org/pdf/1508.04823v5#page=10)

Incomplete

## U2.kappaZero · Step · [p. 10](https://arxiv.org/pdf/1508.04823v5#page=10)

Incomplete

## U2.bimeromorphic · Definition · [p. 10](https://arxiv.org/pdf/1508.04823v5#page=10)

Incomplete

## U2.birInvariance · Step · [p. 10](https://arxiv.org/pdf/1508.04823v5#page=10)

Incomplete

## U2.uniruled · Definition · [p. 10](https://arxiv.org/pdf/1508.04823v5#page=10)

Incomplete

## U2.uniruledKappa · Step · [p. 10](https://arxiv.org/pdf/1508.04823v5#page=10)

Incomplete

## U2.uniruledConverse · Conjecture · [p. 10](https://arxiv.org/pdf/1508.04823v5#page=10)

Incomplete

## U2.gh · Definition · [p. 10](https://arxiv.org/pdf/1508.04823v5#page=10)

Definition implemented

- [`KAWA.GHClose`](../../LeanGeometry/Geometry/Metric/GHClose.lean#L12)
- [`KAWA.GHClose.ghDist_le`](../../LeanGeometry/Geometry/Metric/GromovHausdorff.lean#L47)
- [`KAWA.ghClose_of_ghDist_lt`](../../LeanGeometry/Geometry/Metric/GromovHausdorff.lean#L55)

## U2.ghLimit · Definition · [p. 10](https://arxiv.org/pdf/1508.04823v5#page=10)

Definition implemented

- [`KAWA.GHConverges`](../../LeanGeometry/Geometry/Metric/GHConverges.lean#L13)
- [`KAWA.ghConverges_iff_tendsto`](../../LeanGeometry/Geometry/Metric/GromovHausdorff.lean#L85)

## U3.class · Step · [p. 10–11](https://arxiv.org/pdf/1508.04823v5#page=10)

Original claim proved

- [`KAWA.IsKahlerRicciFlowOn.class_eq`](../../LeanGeometry/KahlerRicciFlow/FlowClass.lean#L120)
- [`KAWA.IsKahlerRicciFlowOn.class_mem`](../../LeanGeometry/KahlerRicciFlow/FlowClass.lean#L126)
- [`KAWA.IsKahlerRicciFlowOn.tendsto_class_slope`](../../LeanGeometry/KahlerRicciFlow/FlowClass.lean#L137)

## 3.1 · Theorem · [p. 11](https://arxiv.org/pdf/1508.04823v5#page=11)

Original claim proved

- [`KAWA.flowTime`](../../LeanGeometry/KahlerRicciFlow/FlowMaximal.lean#L28)
- [`KAWA.flowTime_le_classTime`](../../LeanGeometry/KahlerRicciFlow/FlowMaximal.lean#L61)
- [`KAWA.exists_flow_on_flowTime`](../../LeanGeometry/KahlerRicciFlow/FlowMaximal.lean#L110)
- [`KAWA.isForwardMaximal_iff`](../../LeanGeometry/KahlerRicciFlow/FlowMaximal.lean#L160)
- [`KAWA.exists_forwardMaximal_at_classTime_iff`](../../LeanGeometry/KahlerRicciFlow/FlowMaximal.lean#L212)
- [`KAWA.kahlerRicciFlow_unique`](../../LeanGeometry/KahlerRicciFlow/FlowUniqueness.lean#L49)
- [`KAWA.initial_terminal_solution_of_bounds`](../../LeanGeometry/KahlerRicciFlow/TerminalMetric.lean#L65)
- [`KAWA.positive_flow_time`](supplement/FlowApplication.lean#L24)
- [`KAWA.metric_estimates_of_time_gap`](supplement/FlowApplication.lean#L28)
- [`KAWA.subcritical_terminal`](supplement/SubcriticalTerminal.lean#L31)
- [`KAWA.subcritical_continuation`](supplement/Continuation.lean#L28)
- [`KAWA.continuation_of_time_gap`](supplement/Continuation.lean#L56)
- [`KAWA.classTime_le_flowTime`](supplement/MaximalTime.lean#L30)
- [`KAWA.flowTime_eq_classTime`](supplement/MaximalTime.lean#L41)
- [`KAWA.maximal_existence_time`](supplement/MaximalTime.lean#L47)
- [`KAWA.unique_maximal_flow`](supplement/MaximalTime.lean#L65)

## 3.2 · Corollary · [p. 11](https://arxiv.org/pdf/1508.04823v5#page=11)

Original claim proved

- [`KAWA.classTime_eq_top_iff_neg_firstChern_nef`](../../LeanGeometry/KahlerRicciFlow/FlowClass.lean#L25)
- [`KAWA.classTime_eq_top_iff_of_initial`](../../LeanGeometry/KahlerRicciFlow/FlowClass.lean#L30)
- [`KAWA.IsKahlerRicciFlowOn.nef_of_immortal`](../../LeanGeometry/KahlerRicciFlow/FlowClass.lean#L160)
- [`KAWA.exists_immortal_iff_nef_of_flowTime_eq`](../../LeanGeometry/KahlerRicciFlow/FlowMaximal.lean#L205)
- [`KAWA.flowTime_eq_classTime`](supplement/MaximalTime.lean#L41)
- [`KAWA.immortal_iff_nef`](supplement/MaximalTime.lean#L84)
- [`KAWA.immortal_independent`](supplement/TimeApplication.lean#L56)

## U3.time · Step · [p. 11](https://arxiv.org/pdf/1508.04823v5#page=11)

Original claim proved

- [`KAWA.classTime_spec`](../../LeanGeometry/Geometry/Kahler/ClassRay.lean#L28)
- [`KAWA.classTime_endpoint`](../../LeanGeometry/Geometry/Kahler/ClassRay.lean#L42)

## U3.background · Definition · [p. 11](https://arxiv.org/pdf/1508.04823v5#page=11)

Original claim proved

- [`KAWA.positive_background`](../../LeanGeometry/Geometry/Kahler/ClassRay.lean#L57)
- [`KAWA.background_with_volume`](../../LeanGeometry/Geometry/Kahler/FirstChern.lean#L77)

## U3.volume · Step · [p. 11–12](https://arxiv.org/pdf/1508.04823v5#page=11)

Original claim proved

- [`KAWA.scaleVolume`](../../LeanGeometry/Geometry/Kahler/Volume.lean#L95)
- [`KAWA.ricciVolume_scale`](../../LeanGeometry/Geometry/Kahler/VolumeRicci.lean#L121)
- [`KAWA.prescribed_ricci_volume`](../../LeanGeometry/Geometry/Kahler/FirstChern.lean#L68)
- [`KAWA.background_with_volume`](../../LeanGeometry/Geometry/Kahler/FirstChern.lean#L77)

## 3.3 · Lemma · [p. 12](https://arxiv.org/pdf/1508.04823v5#page=12)

Original claim proved

- [`KAWA.kahlerRicciFlow_iff_potential`](../../LeanGeometry/KahlerRicciFlow/MongeAmpere.lean#L68)
- [`KAWA.flow_equation_iff_integral`](../../LeanGeometry/KahlerRicciFlow/FlowEquation.lean#L79)
- [`KAWA.intervalPotential_integral`](../../LeanGeometry/KahlerRicciFlow/FlowInterval.lean#L92)
- [`KAWA.SmoothScalarFamily.timePrimitive`](../../LeanGeometry/KahlerRicciFlow/TimePrimitive.lean#L190)
- [`KAWA.extDeriv_dC_parameterIntegral`](../../LeanGeometry/Geometry/Complex/ParameterIntegral.lean#L159)
- [`KAWA.intervalPotential_eq_integral_of_eqOn`](../../LeanGeometry/KahlerRicciFlow/FlowInterval.lean#L109)
- [`KAWA.solvesKRF_iff_interval_potential`](../../LeanGeometry/KahlerRicciFlow/IntervalPotential.lean#L32)

## 3.4 · Theorem · [p. 12](https://arxiv.org/pdf/1508.04823v5#page=12)

Original claim proved

- [`KAWA.kahlerRicciFlow_unique`](../../LeanGeometry/KahlerRicciFlow/FlowUniqueness.lean#L49)
- [`KAWA.solvesKRF_unique`](../../LeanGeometry/KahlerRicciFlow/FlowInterval.lean#L69)
- [`KAWA.IsKahlerRicciFlowOn.unique`](../../LeanGeometry/KahlerRicciFlow/FlowClass.lean#L114)

## U3.max · Step · [p. 13](https://arxiv.org/pdf/1508.04823v5#page=13)

Original claim proved

- [`KAWA.potential_difference_heat`](../../LeanGeometry/KahlerRicciFlow/DifferencePotential.lean#L25)
- [`KAWA.potential_difference_extrema`](../../LeanGeometry/KahlerRicciFlow/DifferencePotential.lean#L50)
- [`KAWA.parabolic_potential_unique`](../../LeanGeometry/KahlerRicciFlow/PotentialComparison.lean#L28)

## 3.5 · Theorem · [p. 14](https://arxiv.org/pdf/1508.04823v5#page=14)

Original claim proved

- [`KAWA.kahlerRicciFlow_unique`](../../LeanGeometry/KahlerRicciFlow/FlowUniqueness.lean#L49)
- [`KAWA.flowTime_pos_iff`](../../LeanGeometry/KahlerRicciFlow/FlowMaximal.lean#L52)
- [`KAWA.parabolic_operator_variation`](../../LeanGeometry/KahlerRicciFlow/FlowJets.lean#L111)
- [`KAWA.exists_flow_iff_scalar_log`](../../LeanGeometry/KahlerRicciFlow/ScalarLogFlow.lean#L158)
- [`KAWA.flowTime_pos_iff_scalar_log`](../../LeanGeometry/KahlerRicciFlow/ScalarLogFlow.lean#L230)
- [`KAWA.exists_compatible_initial_jets`](../../LeanGeometry/KahlerRicciFlow/InitialJets.lean#L509)
- [`KAWA.solvesKRF_of_trial_variation`](../../LeanGeometry/KahlerRicciFlow/HeatRecovery.lean#L49)
- [`KAWA.exists_scalar_of_linear_heat`](../../LeanGeometry/KahlerRicciFlow/HeatDomain.lean#L92)
- [`KAWA.exists_trial_heat_step`](../../LeanGeometry/KahlerRicciFlow/TrialHeat.lean#L41)
- [`KAWA.exists_trial_chartForcing`](../../LeanGeometry/KahlerRicciFlow/PerturbedPotential.lean#L94)
- [`KAWA.IsKahlerRicciFlow.dilate`](../../LeanGeometry/KahlerRicciFlow/PerturbedPotential.lean#L126)
- [`KAWA.solvesKRF_of_dilated_log`](../../LeanGeometry/KahlerRicciFlow/PerturbedPotential.lean#L148)
- [`KAWA.exists_forcing_approximation`](../../LeanGeometry/KahlerRicciFlow/ForcingApproximation.lean#L99)
- [`KAWA.exists_chartHeat_of_smooth`](../../LeanGeometry/KahlerRicciFlow/HeatApproximation.lean#L136)
- [`KAWA.contDiffOn_chart_of_trial_evolution`](../../LeanGeometry/KahlerRicciFlow/HeatRegularity.lean#L92)
- [`KAWA.SmoothMetricFamily.exists_heat_bounds`](../../LeanGeometry/KahlerRicciFlow/HeatBounds.lean#L64)
- [`KAWA.exists_trial_of_autonomous_heat`](../../LeanGeometry/KahlerRicciFlow/HeatConstruction.lean#L32)
- [`KAWA.smoothScalarFamily_of_contDiffOn_cover`](../../LeanGeometry/KahlerRicciFlow/HeatExtension.lean#L29)
- [`KAWA.smoothScalarFamily_of_trial_spatial_jets`](../../LeanGeometry/KahlerRicciFlow/HeatExtension.lean#L62)
- [`KAWA.short_time_existence`](supplement/ShortTime.lean#L32)
- [`KAWA.LocalShift.exists_localized_shift`](supplement/ShiftAtCenter.lean#L43)
- [`KAWA.LocalShift.smooth_trial_spatial_jets`](supplement/SpatialTrial.lean#L40)
- [`KAWA.exists_chart_real_jets`](supplement/ChartHessian.lean#L37)
- [`KAWA.LocalShift.recover_comp`](supplement/ShiftHessian.lean#L144)

## U3.holder · Definition · [p. 14](https://arxiv.org/pdf/1508.04823v5#page=14)

Partial

- [`KAWA.chartDerivativeSize`](../../LeanGeometry/KahlerRicciFlow/ShiftJets.lean#L275)
- [`KAWA.chartParabolicSize`](../../LeanGeometry/KahlerRicciFlow/ShiftJets.lean#L285)
- [`KAWA.LocallySmoothOnProduct.chartParabolicSize_finite`](../../LeanGeometry/KahlerRicciFlow/ShiftJets.lean#L377)
- [`LeanGeometry.holderGraph`](../../LeanGeometry/Analysis/PDE/HolderGraph.lean#L26)
- [`LeanGeometry.holderGraph_completeSpace`](../../LeanGeometry/Analysis/PDE/HolderGraph.lean#L41)
- [`LeanGeometry.holderGraph.ext`](../../LeanGeometry/Analysis/PDE/HolderGraph.lean#L59)
- [`LeanGeometry.holderGraph.norm_le_iff`](../../LeanGeometry/Analysis/PDE/HolderGraph.lean#L68)
- [`LeanGeometry.holderGraph.exists_of_bound`](../../LeanGeometry/Analysis/PDE/HolderGraph.lean#L81)
- [`LeanGeometry.spatialJets_of_tendstoUniformlyOn`](../../LeanGeometry/Analysis/PDE/UniformSpatialJets.lean#L27)
- [`KAWA.contDiffAt_of_cover`](../../LeanGeometry/KahlerRicciFlow/AtlasRegularity.lean#L25)
- [`KAWA.chartForcing`](../../LeanGeometry/KahlerRicciFlow/ChartForcing.lean#L26)
- [`KAWA.chartForcing_completeSpace`](../../LeanGeometry/KahlerRicciFlow/ChartForcing.lean#L33)
- [`KAWA.chartForcing_norm_le`](../../LeanGeometry/KahlerRicciFlow/ChartForcing.lean#L79)
- [`KAWA.chartParabolicSize_le_norm`](../../LeanGeometry/KahlerRicciFlow/ChartForcing.lean#L96)
- [`KAWA.exists_chartForcing_iff`](../../LeanGeometry/KahlerRicciFlow/ChartForcing.lean#L111)
- [`KAWA.SmoothScalarFamily.exists_chartForcing_shift`](../../LeanGeometry/KahlerRicciFlow/ChartForcing.lean#L134)
- [`KAWA.potentialValue`](../../LeanGeometry/KahlerRicciFlow/DomainRealization.lean#L35)
- [`KAWA.potentialTime`](../../LeanGeometry/KahlerRicciFlow/DomainRealization.lean#L38)
- [`KAWA.potentialValue_eq_zero`](../../LeanGeometry/KahlerRicciFlow/DomainRealization.lean#L55)
- [`KAWA.potentialTime_spec`](../../LeanGeometry/KahlerRicciFlow/DomainRealization.lean#L96)
- [`KAWA.potentialEntry`](../../LeanGeometry/KahlerRicciFlow/DomainRealization.lean#L127)
- [`KAWA.potentialEntry_spec`](../../LeanGeometry/KahlerRicciFlow/DomainRealization.lean#L136)
- [`KAWA.potentialValue_contDiffAt`](../../LeanGeometry/KahlerRicciFlow/DomainRealization.lean#L149)
- [`KAWA.exists_scalar_of_linear_heat`](../../LeanGeometry/KahlerRicciFlow/HeatDomain.lean#L92)
- [`KAWA.HasLeviLift`](../../LeanGeometry/KahlerRicciFlow/HeatLift.lean#L49)
- [`KAWA.exists_potentialLevi`](../../LeanGeometry/KahlerRicciFlow/HeatLift.lean#L88)
- [`KAWA.JetPoints`](../../LeanGeometry/KahlerRicciFlow/PotentialDomain.lean#L34)
- [`KAWA.JetField`](../../LeanGeometry/KahlerRicciFlow/PotentialDomain.lean#L40)
- [`KAWA.PotentialData`](../../LeanGeometry/KahlerRicciFlow/PotentialDomain.lean#L44)
- [`KAWA.jetSlice`](../../LeanGeometry/KahlerRicciFlow/PotentialDomain.lean#L52)
- [`KAWA.potentialDomain`](../../LeanGeometry/KahlerRicciFlow/PotentialDomain.lean#L101)
- [`KAWA.chartPieces_completeSpace`](../../LeanGeometry/KahlerRicciFlow/PotentialDomain.lean#L163)
- [`KAWA.potentialDomain_complete`](../../LeanGeometry/KahlerRicciFlow/PotentialDomain.lean#L187)
- [`KAWA.tendsto_chartForcing_deriv`](../../LeanGeometry/KahlerRicciFlow/TimeGraph.lean#L73)
- [`LeanGeometry.holderGraph.exists_of_pointwise`](../../LeanGeometry/Analysis/PDE/HolderLimit.lean#L22)
- [`LeanGeometry.holderGraph.exists_half`](../../LeanGeometry/Analysis/PDE/HolderLimit.lean#L45)
- [`LeanGeometry.holderGraph.tendsto_half`](../../LeanGeometry/Analysis/PDE/HolderLimit.lean#L54)
- [`KAWA.potential_half`](../../LeanGeometry/KahlerRicciFlow/PotentialExponent.lean#L71)
- [`KAWA.potential_upgrade`](../../LeanGeometry/KahlerRicciFlow/PotentialExponent.lean#L117)

## U3.operator · Definition · [p. 14](https://arxiv.org/pdf/1508.04823v5#page=14)

Partial

- [`KAWA.smoothMetricFamily_of_potential`](../../LeanGeometry/KahlerRicciFlow/ScalarLogFlow.lean#L80)
- [`KAWA.SmoothMetricFamily.isKahler_of_continuous_logdet`](../../LeanGeometry/KahlerRicciFlow/ScalarLogFlow.lean#L96)
- [`LeanGeometry.holderGraph.exists_strict_descent`](../../LeanGeometry/Analysis/PDE/HolderDescent.lean#L61)
- [`LeanGeometry.holderGraph.exists_strict_log_det_ratio`](../../LeanGeometry/Analysis/PDE/HolderDet.lean#L150)
- [`LeanGeometry.holderGraph.mulCLM`](../../LeanGeometry/Analysis/PDE/HolderLog.lean#L72)
- [`LeanGeometry.holderGraph.mulCLM_apply`](../../LeanGeometry/Analysis/PDE/HolderLog.lean#L75)
- [`LeanGeometry.holderGraph.exists_strict_log_ratio`](../../LeanGeometry/Analysis/PDE/HolderLog.lean#L173)
- [`KAWA.ChartPoints`](../../LeanGeometry/KahlerRicciFlow/MetricLinearization.lean#L28)
- [`KAWA.chartPieces`](../../LeanGeometry/KahlerRicciFlow/MetricLinearization.lean#L31)
- [`KAWA.chartPoint`](../../LeanGeometry/KahlerRicciFlow/MetricLinearization.lean#L105)
- [`KAWA.SmoothMetricFamily.exists_strict_residual`](../../LeanGeometry/KahlerRicciFlow/MetricLinearization.lean#L111)
- [`KAWA.SmoothMetricFamily.eventually_posDef_add`](../../LeanGeometry/KahlerRicciFlow/MetricPerturbation.lean#L64)

## U3.smooth · Step · [p. 15](https://arxiv.org/pdf/1508.04823v5#page=15)

Partial

- [`LeanGeometry.contDiffOn_of_spatial_jets_evolution_with_coefficients`](../../LeanGeometry/Analysis/PDE/TimeBootstrap.lean#L288)
- [`LeanGeometry.contDiffOn_of_spatial_jets_evolution`](../../LeanGeometry/Analysis/PDE/TimeBootstrap.lean#L322)
- [`KAWA.contDiffOn_of_logDet_evolution`](../../LeanGeometry/KahlerRicciFlow/HeatRegularity.lean#L50)
- [`KAWA.contDiffOn_chart_of_trial_evolution`](../../LeanGeometry/KahlerRicciFlow/HeatRegularity.lean#L92)
- [`LeanGeometry.exists_extension_near_initial_face`](../../LeanGeometry/Analysis/PDE/InitialTimeExtension.lean#L162)
- [`LeanGeometry.exists_extension_at_initial_time`](../../LeanGeometry/Analysis/PDE/InitialTimeExtension.lean#L197)
- [`LeanGeometry.holderGraph.exists_continuous_restriction`](../../LeanGeometry/Analysis/PDE/MovingRestriction.lean#L52)
- [`LeanGeometry.contDiffOn_paste_time`](../../LeanGeometry/Analysis/PDE/SmoothPasting.lean#L62)
- [`LeanGeometry.exists_time_jet_extension`](../../LeanGeometry/Analysis/PDE/TimeJetExtension.lean#L180)
- [`LeanGeometry.spatial_jets_of_translations`](../../LeanGeometry/Analysis/PDE/TranslationJets.lean#L54)
- [`LeanGeometry.spatial_jets_of_implicit_translations`](../../LeanGeometry/Analysis/PDE/TranslationJets.lean#L136)
- [`KAWA.smoothScalarFamily_of_contDiffOn_cover`](../../LeanGeometry/KahlerRicciFlow/HeatExtension.lean#L29)
- [`KAWA.smoothScalarFamily_of_trial_spatial_jets`](../../LeanGeometry/KahlerRicciFlow/HeatExtension.lean#L62)
- [`KAWA.exists_translated_pieces`](../../LeanGeometry/KahlerRicciFlow/HeatRestriction.lean#L31)
- [`KAWA.smoothScalarFamily_of_trial_translations`](../../LeanGeometry/KahlerRicciFlow/HeatTranslations.lean#L28)
- [`KAWA.smoothScalarFamily_of_implicit_translations`](../../LeanGeometry/KahlerRicciFlow/HeatTranslations.lean#L66)
- [`KAWA.LocalShift.exists_localized_shift`](supplement/ShiftAtCenter.lean#L43)
- [`KAWA.LocalShift.smooth_trial_spatial_jets`](supplement/SpatialTrial.lean#L40)

## U3.jets · Step · [p. 15](https://arxiv.org/pdf/1508.04823v5#page=15)

Partial

- [`KAWA.IsKahlerRicciFlow.flowPotential_initial_jet`](../../LeanGeometry/KahlerRicciFlow/FlowJets.lean#L42)
- [`KAWA.IsKahlerRicciFlow.flowPotential_second`](../../LeanGeometry/KahlerRicciFlow/FlowJets.lean#L32)
- [`KAWA.exists_compatible_initial_jets`](../../LeanGeometry/KahlerRicciFlow/InitialJets.lean#L509)
- [`KAWA.exists_trial_potential_past_endpoint`](../../LeanGeometry/KahlerRicciFlow/InitialJets.lean#L561)

## U3.shift · Step · [p. 15](https://arxiv.org/pdf/1508.04823v5#page=15)

Partial

- [`KAWA.holder_shift_counterexample`](../../LeanGeometry/Analysis/PDE/HolderShift.lean#L99)
- [`KAWA.holderCusp_quotient`](../../LeanGeometry/Analysis/PDE/HolderShift.lean#L69)
- [`KAWA.holderOnWith_timeShift_sub`](../../LeanGeometry/Analysis/PDE/HolderShift.lean#L155)
- [`KAWA.timeHolderSeminorm_shift_le`](../../LeanGeometry/Analysis/PDE/HolderShift.lean#L191)
- [`KAWA.timeHolderSeminorm_shift_tendsto`](../../LeanGeometry/Analysis/PDE/HolderShift.lean#L202)
- [`KAWA.exists_trial_potential_past_endpoint`](../../LeanGeometry/KahlerRicciFlow/InitialJets.lean#L561)
- [`KAWA.LocallySmoothOnProduct.chartParabolicSize_shift_tendsto`](../../LeanGeometry/KahlerRicciFlow/ShiftJets.lean#L402)
- [`KAWA.exists_trial_potential_with_chart_shift`](../../LeanGeometry/KahlerRicciFlow/ShiftJets.lean#L489)
- [`KAWA.SmoothScalarFamily.exists_chartForcing_shift`](../../LeanGeometry/KahlerRicciFlow/ChartForcing.lean#L134)
- [`KAWA.exists_unit_background`](../../LeanGeometry/KahlerRicciFlow/PerturbedPotential.lean#L78)
- [`KAWA.exists_trial_chartForcing`](../../LeanGeometry/KahlerRicciFlow/PerturbedPotential.lean#L94)

## U3.perturb · Step · [p. 15](https://arxiv.org/pdf/1508.04823v5#page=15)

Partial

- [`KAWA.solvesKRF_of_trial_variation`](../../LeanGeometry/KahlerRicciFlow/HeatRecovery.lean#L49)
- [`KAWA.exists_scalar_of_linear_heat`](../../LeanGeometry/KahlerRicciFlow/HeatDomain.lean#L92)
- [`KAWA.perturb_chartForcing`](../../LeanGeometry/KahlerRicciFlow/PerturbedPotential.lean#L40)
- [`KAWA.SmoothMetricFamily.perturb_heat`](../../LeanGeometry/KahlerRicciFlow/HeatPerturbation.lean#L106)
- [`KAWA.exists_trial_heat_step`](../../LeanGeometry/KahlerRicciFlow/TrialHeat.lean#L41)

## U3.linear · Step · [p. 15–16](https://arxiv.org/pdf/1508.04823v5#page=15)

Partial

- [`KAWA.kahlerLog_potential_variation`](../../LeanGeometry/KahlerRicciFlow/FlowJets.lean#L100)
- [`KAWA.parabolic_operator_variation`](../../LeanGeometry/KahlerRicciFlow/FlowJets.lean#L111)
- [`KAWA.kahlerLog_symbol`](../../LeanGeometry/KahlerRicciFlow/ParabolicSymbol.lean#L51)
- [`KAWA.complexLaplacian_symbol_pos`](../../LeanGeometry/KahlerRicciFlow/ParabolicSymbol.lean#L42)
- [`KAWA.SmoothMetricFamily.kahlerLog_symbol_lower_bound`](../../LeanGeometry/KahlerRicciFlow/ParabolicSymbol.lean#L144)
- [`KAWA.chartForcing_continuous_time`](../../LeanGeometry/KahlerRicciFlow/ForcingTime.lean#L65)
- [`KAWA.chartForcing_hasDerivWithinAt`](../../LeanGeometry/KahlerRicciFlow/ForcingTime.lean#L94)
- [`KAWA.chartLevi`](../../LeanGeometry/KahlerRicciFlow/HeatChart.lean#L27)
- [`KAWA.chartLevi_change`](../../LeanGeometry/KahlerRicciFlow/HeatChart.lean#L31)
- [`KAWA.trace_chartLevi_change`](../../LeanGeometry/KahlerRicciFlow/HeatChart.lean#L49)
- [`KAWA.exists_scalar_of_linear_heat`](../../LeanGeometry/KahlerRicciFlow/HeatDomain.lean#L92)
- [`KAWA.linear_heat_abs_le`](../../LeanGeometry/KahlerRicciFlow/LinearHeatBound.lean#L60)
- [`KAWA.ChartPoints`](../../LeanGeometry/KahlerRicciFlow/MetricLinearization.lean#L28)
- [`KAWA.chartPieces`](../../LeanGeometry/KahlerRicciFlow/MetricLinearization.lean#L31)
- [`KAWA.chartPoint`](../../LeanGeometry/KahlerRicciFlow/MetricLinearization.lean#L105)
- [`KAWA.SmoothMetricFamily.exists_strict_residual`](../../LeanGeometry/KahlerRicciFlow/MetricLinearization.lean#L111)
- [`KAWA.exists_strict_parabolic_residual`](../../LeanGeometry/KahlerRicciFlow/ParabolicLinearization.lean#L46)
- [`LeanGeometry.exists_parabolic_extension`](../../LeanGeometry/Analysis/PDE/ParabolicExtension.lean#L58)
- [`LeanGeometry.exists_smooth_parabolic_approximation_on`](../../LeanGeometry/Analysis/PDE/ParabolicExtension.lean#L120)
- [`LeanGeometry.exists_smooth_parabolic_approximation`](../../LeanGeometry/Analysis/PDE/ParabolicMollifier.lean#L72)
- [`KAWA.exists_forcing_mollifier`](../../LeanGeometry/KahlerRicciFlow/AtlasMollifier.lean#L27)
- [`KAWA.exists_chart_partition`](../../LeanGeometry/KahlerRicciFlow/AtlasPartition.lean#L26)
- [`KAWA.contMDiff_chart_weighted`](../../LeanGeometry/KahlerRicciFlow/AtlasPartition.lean#L45)
- [`KAWA.exists_chartPatch_bound`](../../LeanGeometry/KahlerRicciFlow/ChartPatch.lean#L72)
- [`KAWA.exists_forcing_approximation`](../../LeanGeometry/KahlerRicciFlow/ForcingApproximation.lean#L99)
- [`KAWA.chartHeat`](../../LeanGeometry/KahlerRicciFlow/HeatApproximation.lean#L32)
- [`KAWA.exists_chartHeat_of_approximation`](../../LeanGeometry/KahlerRicciFlow/HeatApproximation.lean#L94)
- [`KAWA.exists_chartHeat_of_smooth`](../../LeanGeometry/KahlerRicciFlow/HeatApproximation.lean#L136)
- [`LeanGeometry.holderGraph.exists_continuous_descent`](../../LeanGeometry/Analysis/PDE/HolderTrace.lean#L32)
- [`LeanGeometry.holderGraph.exists_continuous_trace`](../../LeanGeometry/Analysis/PDE/HolderTrace.lean#L69)
- [`LeanGeometry.surjective_of_time_slices`](../../LeanGeometry/Analysis/PDE/TimeGluing.lean#L55)
- [`KAWA.SmoothMetricFamily.exists_heat_bounds`](../../LeanGeometry/KahlerRicciFlow/HeatBounds.lean#L64)
- [`KAWA.SmoothMetricFamily.exists_heat_equiv`](../../LeanGeometry/KahlerRicciFlow/HeatFreezing.lean#L108)
- [`KAWA.chartHeat_abs_le_on`](../../LeanGeometry/KahlerRicciFlow/HeatMaximum.lean#L87)
- [`KAWA.chartHeat_abs_le`](../../LeanGeometry/KahlerRicciFlow/HeatMaximum.lean#L103)
- [`KAWA.chartHeat_sup_le`](../../LeanGeometry/KahlerRicciFlow/HeatMaximum.lean#L117)
- [`KAWA.potentialValue_zero_of_chartHeat`](../../LeanGeometry/KahlerRicciFlow/HeatMaximum.lean#L135)
- [`KAWA.chartHeat_zero_of_chartHeat`](../../LeanGeometry/KahlerRicciFlow/HeatMaximum.lean#L156)
- [`KAWA.chartHeat_eq_zero`](../../LeanGeometry/KahlerRicciFlow/HeatMaximum.lean#L176)
- [`KAWA.SmoothMetricFamily.exists_heat_operators`](../../LeanGeometry/KahlerRicciFlow/HeatOperators.lean#L92)
- [`KAWA.SmoothMetricFamily.exists_inverse_slices`](../../LeanGeometry/KahlerRicciFlow/HeatSlices.lean#L205)

## U3.maximal · Definition · [p. 16](https://arxiv.org/pdf/1508.04823v5#page=16)

Definition implemented

- [`KAWA.flowTime`](../../LeanGeometry/KahlerRicciFlow/FlowMaximal.lean#L28)
- [`KAWA.exists_flow_iff_le_flowTime`](../../LeanGeometry/KahlerRicciFlow/FlowMaximal.lean#L141)
- [`KAWA.exists_forwardMaximal_iff`](../../LeanGeometry/KahlerRicciFlow/FlowMaximal.lean#L173)
- [`KAWA.positive_flow_time`](supplement/FlowApplication.lean#L24)
- [`KAWA.potential_estimates_of_time_gap`](supplement/PotentialEstimates.lean#L75)

## 3.6 · Theorem · [p. 17](https://arxiv.org/pdf/1508.04823v5#page=17)

Original claim proved

- [`KAWA.uniform_potential_and_speed`](../../LeanGeometry/KahlerRicciFlow/UniformEstimates.lean#L21)
- [`KAWA.initial_metric_equivalence`](../../LeanGeometry/KahlerRicciFlow/TraceEstimate.lean#L70)
- [`KAWA.OpenDomain.global_form_bounds`](supplement/GlobalCK.lean#L31)
- [`KAWA.metric_estimates_of_time_gap`](supplement/FlowApplication.lean#L28)
- [`KAWA.scalarCKNorm`](supplement/ScalarNormDef.lean#L50)
- [`KAWA.scalarCKNorm_bound`](supplement/ScalarNorm.lean#L107)
- [`KAWA.metric_coordinate_bound_of_comparison`](supplement/LogBoundsMetric.lean#L30)
- [`KAWA.log_coordinate_bound_of_comparison`](supplement/LogBounds.lean#L70)
- [`KAWA.flowPotential_spatial_integral`](supplement/PotentialIntegral.lean#L30)
- [`KAWA.flowPotential_spatial_bound`](supplement/PotentialIntegral.lean#L49)
- [`KAWA.subcritical_potential_chart`](supplement/PotentialBounds.lean#L26)
- [`KAWA.subcritical_potential_norm`](supplement/PotentialBounds.lean#L40)
- [`KAWA.subcritical_estimates`](supplement/PotentialEstimates.lean#L31)
- [`KAWA.potential_estimates_of_time_gap`](supplement/PotentialEstimates.lean#L75)
- [`KAWA.metric_and_potential_estimates`](supplement/TimeApplication.lean#L24)

## U3.timeBounds · Step · [p. 17](https://arxiv.org/pdf/1508.04823v5#page=17)

Original claim proved

- [`KAWA.uniform_potential_and_speed`](../../LeanGeometry/KahlerRicciFlow/UniformEstimates.lean#L21)
- [`KAWA.scalarCKNorm_compact`](supplement/CompactNorm.lean#L31)
- [`KAWA.smooth_time_derivative`](supplement/SmoothTimeDerivative.lean#L26)
- [`KAWA.restrict_time_deriv`](supplement/RestrictTime.lean#L13)
- [`KAWA.subcritical_mixed_bounds`](supplement/MixedTimeBounds.lean#L33)
- [`KAWA.mixed_bounds_of_time_gap`](supplement/MixedTimeBounds.lean#L70)
- [`KAWA.metric_and_potential_estimates`](supplement/TimeApplication.lean#L24)

## U3.limit · Step · [p. 17](https://arxiv.org/pdf/1508.04823v5#page=17)

Original claim proved

- [`KAWA.terminal_potential_of_speed`](../../LeanGeometry/KahlerRicciFlow/TerminalPotential.lean#L25)
- [`KAWA.initial_terminal_potential`](../../LeanGeometry/KahlerRicciFlow/TerminalPotential.lean#L66)
- [`KAWA.initial_metric_equivalence`](../../LeanGeometry/KahlerRicciFlow/TraceEstimate.lean#L70)
- [`KAWA.smooth_limit_of_pointwise_local_bounds`](../../LeanGeometry/KahlerRicciFlow/TerminalJets.lean#L26)
- [`KAWA.smooth_potential_of_pointwise`](../../LeanGeometry/KahlerRicciFlow/TerminalJets.lean#L67)
- [`KAWA.initial_terminal_potential_smooth`](../../LeanGeometry/KahlerRicciFlow/TerminalJets.lean#L90)
- [`KAWA.terminal_form_limit`](../../LeanGeometry/KahlerRicciFlow/TerminalMetric.lean#L21)
- [`KAWA.initial_terminal_form_isKahler`](../../LeanGeometry/KahlerRicciFlow/TerminalMetric.lean#L43)
- [`KAWA.initial_terminal_solution_of_bounds`](../../LeanGeometry/KahlerRicciFlow/TerminalMetric.lean#L65)
- [`KAWA.subcritical_terminal`](supplement/SubcriticalTerminal.lean#L31)
- [`KAWA.terminal_form_jet_limit`](supplement/EndMetricJets.lean#L72)
- [`KAWA.terminal_metricMatrix_jet_limit`](supplement/EndMetricJets.lean#L118)
- [`KAWA.tendsto_scalarCKNorm_sub`](supplement/ScalarNormLimit.lean#L44)

## U3.extend · Step · [p. 18](https://arxiv.org/pdf/1508.04823v5#page=18)

Original claim proved

- [`KAWA.terminal_kahlerLog_limit`](supplement/EndMetricLog.lean#L19)
- [`KAWA.joinAt_derivative`](supplement/JoinAt.lean#L35)
- [`KAWA.continuous_joinAt_jets`](supplement/SeamJets.lean#L41)
- [`KAWA.joinAt_scalar_equation`](supplement/SeamEquation.lean#L37)
- [`KAWA.smooth_of_spatial_evolution`](supplement/SeamSmooth.lean#L97)
- [`KAWA.restart_flow`](supplement/RestartFlow.lean#L33)
- [`KAWA.subcritical_continuation`](supplement/Continuation.lean#L28)
- [`KAWA.continuation_of_time_gap`](supplement/Continuation.lean#L56)

## 3.7 · Lemma · [p. 18](https://arxiv.org/pdf/1508.04823v5#page=18)

Original claim proved

- [`KAWA.potential_bound`](../../LeanGeometry/KahlerRicciFlow/PotentialBound.lean#L73)
- [`KAWA.initial_potential_bound`](../../LeanGeometry/KahlerRicciFlow/FlowBound.lean#L69)
- [`KAWA.uniform_potential_and_speed`](../../LeanGeometry/KahlerRicciFlow/UniformEstimates.lean#L21)

## 3.8 · Lemma · [p. 19](https://arxiv.org/pdf/1508.04823v5#page=19)

Original claim proved

- [`KAWA.speed_comparison`](../../LeanGeometry/KahlerRicciFlow/FlowSpeed.lean#L45)
- [`KAWA.initial_speed_bound`](../../LeanGeometry/KahlerRicciFlow/FlowSpeed.lean#L117)
- [`KAWA.uniform_potential_and_speed`](../../LeanGeometry/KahlerRicciFlow/UniformEstimates.lean#L21)

## U3.evolution · Step · [p. 19](https://arxiv.org/pdf/1508.04823v5#page=19)

Original claim proved

- [`KAWA.IsKahlerRicciFlow.kahlerLog_heat_within`](../../LeanGeometry/KahlerRicciFlow/FlowEvolution.lean#L107)
- [`KAWA.heat_first`](../../LeanGeometry/Geometry/Kahler/MetricTracePositive.lean#L84)
- [`KAWA.heat_second`](../../LeanGeometry/Geometry/Kahler/MetricTracePositive.lean#L97)
- [`KAWA.potential_heat`](../../LeanGeometry/KahlerRicciFlow/FlowHeat.lean#L20)

## U3.traceTime · Step · [p. 19](https://arxiv.org/pdf/1508.04823v5#page=19)

Original claim proved

- [`KAWA.heat_first`](../../LeanGeometry/Geometry/Kahler/MetricTracePositive.lean#L84)
- [`KAWA.heat_second`](../../LeanGeometry/Geometry/Kahler/MetricTracePositive.lean#L97)
- [`KAWA.metricTrace_pos`](../../LeanGeometry/Geometry/Kahler/MetricTracePositive.lean#L46)
- [`KAWA.combined_heat`](../../LeanGeometry/KahlerRicciFlow/FlowHeat.lean#L35)

## U3.scalar · Step · [p. 20](https://arxiv.org/pdf/1508.04823v5#page=20)

Original claim proved

- [`KAWA.IsKahlerRicciFlow.hasDerivWithinAt_kahlerLog`](../../LeanGeometry/KahlerRicciFlow/FlowEvolution.lean#L82)
- [`KAWA.IsKahlerRicciFlow.flowPotential_second`](../../LeanGeometry/KahlerRicciFlow/FlowJets.lean#L32)
- [`KAWA.IsKahlerRicciFlow.hasDerivAt_ricciMatrix`](../../LeanGeometry/KahlerRicciFlow/ScalarEvolution.lean#L208)
- [`KAWA.IsKahlerRicciFlow.scalar_heat`](../../LeanGeometry/KahlerRicciFlow/ScalarEvolution.lean#L327)
- [`KAWA.IsKahlerRicciFlow.scalar_inf_le`](../../LeanGeometry/KahlerRicciFlow/ScalarEvolution.lean#L388)
- [`KAWA.initial_scalar_bound`](../../LeanGeometry/KahlerRicciFlow/ScalarEvolution.lean#L399)

## 3.9 · Theorem · [p. 20](https://arxiv.org/pdf/1508.04823v5#page=20)

Original claim proved

- [`KAWA.initial_trace_bound`](../../LeanGeometry/KahlerRicciFlow/TraceEstimate.lean#L59)
- [`KAWA.flow_trace_and_metric_bounds`](../../LeanGeometry/KahlerRicciFlow/TraceEstimate.lean#L21)
- [`KAWA.log_trace_heat`](../../LeanGeometry/KahlerRicciFlow/TraceEvolution.lean#L72)
- [`KAWA.trace_barrier`](../../LeanGeometry/KahlerRicciFlow/TraceBarrier.lean#L105)

## U3.traceEvolution · Step · [p. 20–21](https://arxiv.org/pdf/1508.04823v5#page=20)

Partial

- [`KAWA.IsKahlerRicciFlow.hasDerivWithinAt_trace`](../../LeanGeometry/KahlerRicciFlow/TraceTime.lean#L20)
- [`KAWA.relativeMetricDerivative`](../../LeanGeometry/Geometry/Kahler/TraceDerivatives.lean#L26)
- [`KAWA.wirtingerBar_wirtinger_relative_trace`](../../LeanGeometry/Geometry/Kahler/TraceDerivatives.lean#L126)
- [`KAWA.loweredCurvature_pair`](../../LeanGeometry/Geometry/Kahler/TraceContraction.lean#L47)
- [`KAWA.contraction_trace_ricci`](../../LeanGeometry/Geometry/Kahler/TraceContraction.lean#L63)
- [`KAWA.relative_trace_laplacian`](../../LeanGeometry/KahlerRicciFlow/TraceSpatial.lean#L37)
- [`KAWA.background_curvature_bound`](../../LeanGeometry/Geometry/Kahler/BackgroundCurvature.lean#L178)
- [`KAWA.trace_heat`](../../LeanGeometry/KahlerRicciFlow/TraceEvolution.lean#L45)

## U3.logTrace · Step · [p. 21](https://arxiv.org/pdf/1508.04823v5#page=21)

Original claim proved

- [`KAWA.traceTensorSquare_indices`](../../LeanGeometry/Analysis/Matrix/TraceSquare.lean#L29)
- [`KAWA.traceTensorSquare_nonneg`](../../LeanGeometry/Analysis/Matrix/TraceSquare.lean#L66)
- [`KAWA.relative_trace_square_identity`](../../LeanGeometry/KahlerRicciFlow/TraceIdentity.lean#L22)
- [`KAWA.relative_trace_gradient_le`](../../LeanGeometry/KahlerRicciFlow/TraceSpatial.lean#L69)
- [`KAWA.relative_log_trace_laplacian`](../../LeanGeometry/KahlerRicciFlow/TraceSpatial.lean#L82)
- [`KAWA.IsKahlerRicciFlow.deriv_log_trace`](../../LeanGeometry/KahlerRicciFlow/TraceTime.lean#L39)
- [`KAWA.log_trace_heat`](../../LeanGeometry/KahlerRicciFlow/TraceEvolution.lean#L72)

## 3.10 · Corollary · [p. 22](https://arxiv.org/pdf/1508.04823v5#page=22)

Original claim proved

- [`KAWA.initial_metric_equivalence`](../../LeanGeometry/KahlerRicciFlow/TraceEstimate.lean#L70)
- [`KAWA.flow_trace_and_metric_bounds`](../../LeanGeometry/KahlerRicciFlow/TraceEstimate.lean#L21)
- [`KAWA.reverse_trace_bound`](../../LeanGeometry/KahlerRicciFlow/MetricEquivalence.lean#L36)
- [`KAWA.metric_le_trace_mul`](../../LeanGeometry/Geometry/Kahler/MetricOrder.lean#L55)

## U3.eigen · Step · [p. 22](https://arxiv.org/pdf/1508.04823v5#page=22)

Original claim proved

- [`KAWA.eigenvalue_lower_bound`](../../LeanGeometry/Analysis/Matrix/SpectralBounds.lean#L17)

## 3.11 · Theorem · [p. 23](https://arxiv.org/pdf/1508.04823v5#page=23)

Original claim proved

- [`KAWA.calabiEnergy_connection`](../../LeanGeometry/KahlerRicciFlow/CalabiControl.lean#L66)
- [`KAWA.calabiEnergy_change`](../../LeanGeometry/KahlerRicciFlow/CalabiInvariant.lean#L90)
- [`KAWA.SmoothMetricFamily.locallySmooth_calabiEnergy`](../../LeanGeometry/KahlerRicciFlow/CalabiInvariant.lean#L120)
- [`KAWA.calabiFunction`](../../LeanGeometry/KahlerRicciFlow/CalabiInvariant.lean#L178)
- [`KAWA.trace_heat_calabiFunction_on`](../../LeanGeometry/KahlerRicciFlow/CalabiInvariant.lean#L229)
- [`KAWA.negative_normalized_chart_bound_of_midpoint`](../../LeanGeometry/KahlerRicciFlow/TimeSlab.lean#L138)
- [`KAWA.chartNorm_le_of_metric_upper`](../../LeanGeometry/Geometry/Kahler/ChartNorm.lean#L66)
- [`LeanGeometry.sndFDeriv_flat_bilinear`](../../LeanGeometry/Analysis/PDE/FlatJetHessian.lean#L70)
- [`KAWA.sum_frame_hessian_eq_wirtingerBar`](../../LeanGeometry/Geometry/Complex/FrameHessian.lean#L107)
- [`KAWA.connectionFrameLaplacian`](../../LeanGeometry/KahlerRicciFlow/CalabiCancellation.lean#L140)
- [`KAWA.IsKahlerRicciFlow.calabi_heat_connection`](../../LeanGeometry/KahlerRicciFlow/CalabiCancellation.lean#L225)
- [`KAWA.IsKahlerRicciFlow.calabi_heat_le_connection`](../../LeanGeometry/KahlerRicciFlow/CalabiCancellation.lean#L273)
- [`KAWA.connectionSquare`](../../LeanGeometry/KahlerRicciFlow/CalabiConnection.lean#L30)
- [`KAWA.connectionDifferenceFrame`](../../LeanGeometry/KahlerRicciFlow/CalabiConnection.lean#L35)
- [`KAWA.calabiDirectionSq_connection`](../../LeanGeometry/KahlerRicciFlow/CalabiConnection.lean#L84)
- [`KAWA.calabiDissipation_connection`](../../LeanGeometry/KahlerRicciFlow/CalabiConnection.lean#L147)
- [`KAWA.differentiable_chernFrame`](../../LeanGeometry/KahlerRicciFlow/CalabiCurvature.lean#L28)
- [`KAWA.wirtingerBar_connectionDifferenceFrame`](../../LeanGeometry/KahlerRicciFlow/CalabiCurvature.lean#L87)
- [`KAWA.complexLaplacian_mul_self`](../../LeanGeometry/KahlerRicciFlow/CalabiCutoff.lean#L107)
- [`KAWA.chart_derivative_bound_of_calabi_evolution`](../../LeanGeometry/KahlerRicciFlow/CalabiCutoff.lean#L230)
- [`KAWA.norm_sq_le_traceTensorSquare_mul_diag`](../../LeanGeometry/KahlerRicciFlow/CalabiDerivative.lean#L75)
- [`KAWA.exists_chart_derivative_sq_bound_of_metric_upper`](../../LeanGeometry/KahlerRicciFlow/CalabiDerivative.lean#L242)
- [`KAWA.exists_chart_derivative_bound_of_calabiEnergy`](../../LeanGeometry/KahlerRicciFlow/CalabiDerivative.lean#L281)
- [`KAWA.trace_heat_chart_derivative_on`](../../LeanGeometry/KahlerRicciFlow/CalabiDerivative.lean#L297)
- [`KAWA.calabiDissipation_eq_of_factor`](../../LeanGeometry/KahlerRicciFlow/CalabiFactor.lean#L60)
- [`KAWA.chart_derivative_bound_of_calabi_heat`](../../LeanGeometry/KahlerRicciFlow/CalabiFirst.lean#L31)
- [`KAWA.calabiDirectionSq`](../../LeanGeometry/KahlerRicciFlow/CalabiKato.lean#L42)
- [`KAWA.calabiDirectionSq_nonneg`](../../LeanGeometry/KahlerRicciFlow/CalabiKato.lean#L47)
- [`KAWA.sq_deriv_calabiEnergy_le`](../../LeanGeometry/KahlerRicciFlow/CalabiKato.lean#L53)
- [`KAWA.calabiDissipation`](../../LeanGeometry/KahlerRicciFlow/CalabiKato.lean#L91)
- [`KAWA.calabiDissipation_nonneg`](../../LeanGeometry/KahlerRicciFlow/CalabiKato.lean#L96)
- [`KAWA.gradientNormSq_calabiFunction_le`](../../LeanGeometry/KahlerRicciFlow/CalabiKato.lean#L103)
- [`KAWA.complexLaplacian_frame`](../../LeanGeometry/KahlerRicciFlow/CalabiLaplacian.lean#L29)
- [`KAWA.calabi_cutoff_bound`](../../LeanGeometry/KahlerRicciFlow/CalabiLocal.lean#L60)
- [`KAWA.chart_derivative_bound_of_calabi_cutoff_heat`](../../LeanGeometry/KahlerRicciFlow/CalabiLocal.lean#L171)
- [`KAWA.wirtingerBar_wirtinger_chernFrame_metric`](../../LeanGeometry/KahlerRicciFlow/CalabiMetric.lean#L78)
- [`KAWA.sum_frame_hessian_chernFrame_metric`](../../LeanGeometry/KahlerRicciFlow/CalabiMetric.lean#L110)
- [`KAWA.calabiPair`](../../LeanGeometry/KahlerRicciFlow/CalabiPair.lean#L31)
- [`KAWA.calabiPair_apply`](../../LeanGeometry/KahlerRicciFlow/CalabiPair.lean#L48)
- [`KAWA.calabiPair_self`](../../LeanGeometry/KahlerRicciFlow/CalabiPair.lean#L52)
- [`KAWA.contDiffAt_calabiPair`](../../LeanGeometry/KahlerRicciFlow/CalabiPair.lean#L63)
- [`KAWA.calabiSecond`](../../LeanGeometry/KahlerRicciFlow/CalabiSpace.lean#L81)
- [`KAWA.sndFDeriv_calabiEnergy`](../../LeanGeometry/KahlerRicciFlow/CalabiSpace.lean#L92)
- [`KAWA.complexLaplacian_calabiFunction`](../../LeanGeometry/KahlerRicciFlow/CalabiSpace.lean#L128)
- [`KAWA.IsKahlerRicciFlow.calabi_heat_identity`](../../LeanGeometry/KahlerRicciFlow/CalabiSpace.lean#L144)
- [`KAWA.calabi_tensor_second`](../../LeanGeometry/KahlerRicciFlow/CalabiTensor.lean#L88)
- [`KAWA.IsKahlerRicciFlow.hasDerivAt_chernSymbol`](../../LeanGeometry/KahlerRicciFlow/CalabiTime.lean#L56)
- [`KAWA.IsKahlerRicciFlow.hasDerivAt_connectionDifference`](../../LeanGeometry/KahlerRicciFlow/CalabiTime.lean#L79)
- [`KAWA.calabiContraction`](../../LeanGeometry/KahlerRicciFlow/CalabiTime.lean#L93)
- [`KAWA.IsKahlerRicciFlow.hasDerivAt_calabiEnergy`](../../LeanGeometry/KahlerRicciFlow/CalabiTime.lean#L126)
- [`KAWA.calabiPair_variation`](../../LeanGeometry/KahlerRicciFlow/CalabiVariation.lean#L74)
- [`KAWA.pullThree`](../../LeanGeometry/KahlerRicciFlow/ChernFrame.lean#L25)
- [`KAWA.traceTensorSquare_pullThree`](../../LeanGeometry/KahlerRicciFlow/ChernFrame.lean#L55)
- [`KAWA.chernFrame`](../../LeanGeometry/KahlerRicciFlow/ChernFrame.lean#L73)
- [`KAWA.chernFrame_center`](../../LeanGeometry/KahlerRicciFlow/ChernFrame.lean#L87)
- [`KAWA.differentiableAt_chernFrame`](../../LeanGeometry/KahlerRicciFlow/ChernFrame.lean#L91)
- [`KAWA.chernFrame_compatibility`](../../LeanGeometry/KahlerRicciFlow/ChernFrame.lean#L100)
- [`KAWA.sq_deriv_traceTensorSquare_le`](../../LeanGeometry/KahlerRicciFlow/KatoDirection.lean#L61)
- [`KAWA.fderiv_traceTensorSquare_eq_of_flat_jet`](../../LeanGeometry/KahlerRicciFlow/KatoFrame.lean#L52)
- [`KAWA.fderiv_frame_eq_zero`](../../LeanGeometry/KahlerRicciFlow/KatoFrame.lean#L65)
- [`KAWA.gradientNormSq_frame`](../../LeanGeometry/KahlerRicciFlow/KatoGradient.lean#L29)
- [`KAWA.chernSymbol_smooth`](../../LeanGeometry/Geometry/Kahler/ChernBianchi.lean#L57)
- [`KAWA.chernCurvature_smooth`](../../LeanGeometry/Geometry/Kahler/ChernBianchi.lean#L71)
- [`KAWA.chernCurvature_differentiableAt`](../../LeanGeometry/Geometry/Kahler/ChernBianchi.lean#L80)
- [`KAWA.chernCurvature_bianchi`](../../LeanGeometry/Geometry/Kahler/ChernBianchi.lean#L122)
- [`KAWA.chernCovDerivative`](../../LeanGeometry/Geometry/Kahler/ChernDerivative.lean#L24)
- [`KAWA.chernCovDerivative_change`](../../LeanGeometry/Geometry/Kahler/ChernDerivative.lean#L30)
- [`KAWA.chernCovDerivative_symm`](../../LeanGeometry/Geometry/Kahler/ContractedBianchi.lean#L129)
- [`KAWA.contracted_chern_bianchi`](../../LeanGeometry/Geometry/Kahler/ContractedBianchi.lean#L140)
- [`KAWA.backgroundContraction`](../../LeanGeometry/KahlerRicciFlow/CalabiBackground.lean#L33)
- [`KAWA.IsKahlerRicciFlow.connection_heat_background`](../../LeanGeometry/KahlerRicciFlow/CalabiBackground.lean#L43)
- [`KAWA.IsKahlerRicciFlow.calabi_heat_background`](../../LeanGeometry/KahlerRicciFlow/CalabiBackground.lean#L70)
- [`KAWA.IsKahlerRicciFlow.calabi_heat_le_background`](../../LeanGeometry/KahlerRicciFlow/CalabiBackground.lean#L86)
- [`KAWA.exists_background_contraction_bound`](../../LeanGeometry/KahlerRicciFlow/CalabiBackgroundBound.lean#L74)
- [`KAWA.connectionFrameLaplacian_eq`](../../LeanGeometry/KahlerRicciFlow/CalabiMixed.lean#L223)
- [`KAWA.exists_calabi_evolution_of_comparison`](../../LeanGeometry/KahlerRicciFlow/CalabiUniform.lean#L44)
- [`KAWA.chart_derivative_bound_of_comparison`](../../LeanGeometry/KahlerRicciFlow/CalabiUniform.lean#L84)
- [`KAWA.exists_metric_inverse_bound`](../../LeanGeometry/KahlerRicciFlow/ChartInverseBound.lean#L58)
- [`KAWA.exists_curvature_contraction_bound`](../../LeanGeometry/KahlerRicciFlow/CurvatureContractionBound.lean#L85)
- [`KAWA.traceTensorSquare_le_trace_pow_three`](../../LeanGeometry/KahlerRicciFlow/CalabiIntrinsic.lean#L63)
- [`KAWA.relativeMetricDerivative_change`](../../LeanGeometry/KahlerRicciFlow/CalabiIntrinsic.lean#L89)
- [`KAWA.relativeMetricDerivative_adjoint`](../../LeanGeometry/KahlerRicciFlow/CalabiIntrinsic.lean#L106)
- [`KAWA.backgroundFirstNorm`](../../LeanGeometry/KahlerRicciFlow/CalabiIntrinsic.lean#L148)
- [`KAWA.backgroundFirstNorm_apply`](../../LeanGeometry/KahlerRicciFlow/CalabiIntrinsic.lean#L158)
- [`KAWA.backgroundFirstNorm_frame`](../../LeanGeometry/KahlerRicciFlow/CalabiIntrinsic.lean#L178)
- [`KAWA.backgroundFirstNorm_le`](../../LeanGeometry/KahlerRicciFlow/CalabiIntrinsic.lean#L198)
- [`KAWA.calabiFunction_bound_of_comparison`](../../LeanGeometry/KahlerRicciFlow/CalabiIntrinsic.lean#L242)
- [`KAWA.backgroundFirstNorm_bound_of_comparison`](../../LeanGeometry/KahlerRicciFlow/CalabiIntrinsic.lean#L338)
- [`KAWA.OpenDomain.intrinsic_first_bound_on_open`](supplement/OpenRealCompact.lean#L80)
- [`KAWA.OpenDomain.intrinsicSize_eq`](supplement/OpenRealCompact.lean#L34)
- [`KAWA.OpenDomain.first_bound_on_open`](supplement/OpenSubset.lean#L44)
- [`KAWA.OpenDomain.real_first_bound_on_chart`](supplement/OpenReal.lean#L37)
- [`KAWA.OpenDomain.chart_derivative_bound_of_comparison`](supplement/OpenChart.lean#L30)
- [`KAWA.OpenDomain.metricMatrix_parabolic_of_comparison`](supplement/OpenMetricClock.lean#L144)
- [`KAWA.RealChart.exists_kahler_chart_bound`](supplement/IntrinsicOrderKahler.lean#L134)
- [`KAWA.RealChart.chartForm_covariantJet_change`](supplement/IntrinsicOrderOverlap.lean#L119)
- [`KAWA.RealChart.chartMetric_covariantJet_change`](supplement/IntrinsicOrderOverlap.lean#L137)
- [`KAWA.Cutoff.small_cylinder_hessian_vector`](supplement/FreezeInteriorVector.lean#L114)
- [`KAWA.OpenDomain.local_derivative_estimates`](supplement/LocalEstimates.lean#L57)
- [`KAWA.OpenDomain.local_form_bounds`](supplement/LocalEstimates.lean#L31)
- [`KAWA.OpenDomain.intrinsic_higher_bound_on_open`](supplement/OpenHigher.lean#L48)
- [`KAWA.OpenDomain.cylinder_gain`](supplement/JetStep.lean#L52)
- [`KAWA.prolong_equation`](supplement/Prolong.lean#L210)
- [`KAWA.OpenDomain.spatial_jet_bounds`](supplement/JetInduction.lean#L44)
- [`KAWA.OpenDomain.metric_spatial_jet_bounds`](supplement/MetricCylinder.lean#L46)
- [`KAWA.OpenDomain.chart_spatial_jets_of_comparison`](supplement/MetricTime.lean#L54)
- [`KAWA.RealChart.christoffel_chartJ`](supplement/KahlerParallel.lean#L55)
- [`KAWA.OpenDomain.formCKNorm`](supplement/MixedCKNorm.lean#L55)
- [`KAWA.OpenDomain.mixedSize_sq_eq_contraction`](supplement/MixedContraction.lean#L73)

## U3.global · Step · [p. 23](https://arxiv.org/pdf/1508.04823v5#page=23)

Original claim proved

- [`KAWA.metric_estimates_of_time_gap`](supplement/FlowApplication.lean#L28)
- [`KAWA.OpenDomain.global_form_bounds`](supplement/GlobalCK.lean#L31)
- [`KAWA.metric_and_potential_estimates`](supplement/TimeApplication.lean#L24)

## U3.schauder · Step · [p. 23](https://arxiv.org/pdf/1508.04823v5#page=23)

Incomplete

## U3.surface · Step · [p. 23](https://arxiv.org/pdf/1508.04823v5#page=23)

Partial

- [`KAWA.curveBasis`](examples/CurveDegree.lean#L47)
- [`KAWA.curveBasis_apply`](examples/CurveDegree.lean#L56)
- [`KAWA.curve_degree_flow`](examples/CurveDegree.lean#L59)
- [`KAWA.curve_class_injective`](examples/CurveDegree.lean#L38)
- [`KAWA.Uni.uniformize_compact`](uniformization/UniClassify.lean#L32)
- [`KAWA.Uni.uniformize_zero`](uniformization/UniClassify.lean#L40)
- [`KAWA.Uni.uniformize_one`](uniformization/UniClassify.lean#L61)
- [`KAWA.Uni.uniformize_higher`](uniformization/UniClassify.lean#L78)

## 3.12 · Example · [p. 23–24](https://arxiv.org/pdf/1508.04823v5#page=23)

Original claim proved

- [`KAWA.Uni.example_3_12`](uniformization/UniCurves.lean#L37)
- [`KAWA.Uni.sphere_simplyConnected`](uniformization/UniSphereTopology.lean#L95)
- [`KAWA.Uni.uniformize_zero`](uniformization/UniClassify.lean#L40)
- [`KAWA.Sphere.fubiniStudy`](examples/FubiniStudy.lean#L17)
- [`KAWA.Sphere.fubiniStudy_local`](examples/FubiniStudy.lean#L29)
- [`KAWA.Sphere.fubiniStudy_ricci`](examples/FubiniStudy.lean#L42)
- [`KAWA.Sphere.fubiniStudy_integral`](examples/SphereFlow.lean#L22)
- [`KAWA.Sphere.fubiniStudy_top_integral`](examples/SphereFlow.lean#L30)
- [`KAWA.Sphere.fubiniStudy_cone`](examples/SphereFlow.lean#L36)
- [`KAWA.Sphere.projective_line_flow`](examples/SphereFlow.lean#L45)
- [`KAWA.projective_line_transport`](examples/SphereTransport.lean#L30)
- [`KAWA.flowTime_of_class_test`](examples/ClassLifespan.lean#L23)

## 3.13 · Example · [p. 24](https://arxiv.org/pdf/1508.04823v5#page=24)

Original claim proved

- [`KAWA.Uni.example_3_13`](uniformization/UniCurves.lean#L66)
- [`KAWA.Uni.uniformize_one`](uniformization/UniClassify.lean#L61)
- [`KAWA.Uni.torus_no_disk`](uniformization/UniAbelianPath.lean#L71)
- [`KAWA.Uni.torus_no_sphere`](uniformization/UniAbelianPath.lean#L48)
- [`KAWA.Uni.plane_torus_vector`](uniformization/UniPlane.lean#L94)
- [`KAWA.Uni.isZLattice_of_torus_compact`](uniformization/UniPlaneLattice.lean#L49)
- [`KAWA.Uni.torus_finrank`](uniformization/UniPlaneLattice.lean#L52)
- [`KAWA.Torus.non_biholomorphic_tori`](examples/TorusExamples.lean#L107)
- [`KAWA.exists_flat_metric`](examples/FlatDescent.lean#L64)
- [`KAWA.torus_flow_transfer`](examples/TorusTransfer.lean#L25)
- [`KAWA.torus_flow`](examples/TorusFlow.lean#L46)

## 3.14 · Example · [p. 24](https://arxiv.org/pdf/1508.04823v5#page=24)

Original claim proved

- [`KAWA.Uni.example_3_14`](uniformization/UniCurves.lean#L182)
- [`KAWA.Uni.diskResult`](uniformization/UniCurves.lean#L141)
- [`KAWA.Uni.uniformize_higher`](uniformization/UniClassify.lean#L78)
- [`KAWA.Uni.cover_trichotomy`](uniformization/UniClassify.lean#L47)
- [`KAWA.Uni.genus_no_plane`](uniformization/UniNoPlane.lean#L79)
- [`KAWA.Uni.genus_infinite`](uniformization/UniWinding.lean#L88)
- [`KAWA.Uni.diskAction_free`](uniformization/UniDiscGroup.lean#L36)
- [`KAWA.Uni.diskAction_analytic`](uniformization/UniDiscGroup.lean#L71)
- [`KAWA.Uni.diskAction_proper`](uniformization/UniDiscGroup.lean#L85)
- [`KAWA.Uni.disk_quotient`](uniformization/UniDiskQuotient.lean#L23)
- [`KAWA.Uni.disk_isometry_flow`](uniformization/UniCurves.lean#L87)
- [`KAWA.disc_schwarz_pick`](examples/DiscSchwarz.lean#L99)
- [`KAWA.Disc.metric`](examples/DiscMetric.lean#L23)
- [`KAWA.Disc.disc_flow`](examples/DiscFlow.lean#L23)
- [`KAWA.biholoPull_ricci`](examples/BiholoRicci.lean#L77)
- [`KAWA.biholoPull_volume`](examples/VolumeTransfer.lean#L68)
- [`KAWA.normalized_class_limit`](examples/CurveExpand.lean#L24)

## 3.15 · Example · [p. 24–25](https://arxiv.org/pdf/1508.04823v5#page=24)

Original claim proved

- [`KAWA.SphereProduct.productBasis`](examples/ProductBasis.lean#L58)
- [`KAWA.SphereProduct.product_coordinates`](examples/ProductBasis.lean#L45)
- [`KAWA.SphereProduct.product_cone_iff`](examples/ProductCone.lean#L17)
- [`KAWA.SphereProduct.prod_ricci`](examples/ProductRicci.lean#L55)
- [`KAWA.SphereProduct.product_chern`](examples/ProductFlow.lean#L28)
- [`KAWA.SphereProduct.product_top_integral`](examples/ProductVolume.lean#L20)
- [`KAWA.SphereProduct.product_flow`](examples/ProductFlow.lean#L33)

## U3.blowup · Step · [p. 25](https://arxiv.org/pdf/1508.04823v5#page=25)

Original claim proved

- [`KAWA.Plane.adapted`](examples/PlaneLocalPullback.lean#L50)
- [`KAWA.Plane.adaptedBlowdown`](examples/PlaneAdaptedBlowdown.lean#L34)
- [`KAWA.Plane.adaptedBlowdown_center_iff`](examples/PlaneAdaptedBlowdown.lean#L43)
- [`KAWA.Plane.adaptedBlowdown_hyperplane`](examples/PlaneAdaptedBlowdown.lean#L55)
- [`KAWA.Plane.adaptedPunctured`](examples/PlaneAdaptedBlowdown.lean#L78)
- [`KAWA.Plane.adapted_line_dual`](examples/PlaneAdaptedDuality.lean#L22)
- [`KAWA.Plane.adapted_class`](examples/PlaneAdaptedDuality.lean#L44)
- [`KAWA.Plane.normalized_self_intersection`](examples/PlaneVolume.lean#L48)
- [`KAWA.Ruled.basis`](examples/RuledBasis.lean#L77)
- [`KAWA.Ruled.coordinates`](examples/RuledBasis.lean#L69)
- [`KAWA.Ruled.chern`](examples/RuledRicci.lean#L75)
- [`KAWA.Ruled.basis_intersections`](examples/RuledIntersection.lean#L66)
- [`KAWA.Ruled.duality`](examples/RuledCriterion.lean#L23)
- [`KAWA.Ruled.criterion`](examples/RuledCriterion.lean#L32)
- [`KAWA.Ruled.cone`](examples/RuledClass.lean#L37)
- [`KAWA.Ruled.supported_representative`](examples/RuledSupport.lean#L170)

## 3.16 · Example · [p. 25–26](https://arxiv.org/pdf/1508.04823v5#page=25)

Counterexample and correction proved

- [`KAWA.Ruled.blowup_flow`](examples/RuledFlow.lean#L23)
- [`KAWA.Ruled.blowup_lifespan`](examples/RuledFlow.lean#L74)
- [`KAWA.Plane.adapted_lifespan`](examples/PlaneAdaptedDuality.lean#L48)
- [`KAWA.Ruled.initial_volume`](examples/RuledCriterion.lean#L43)
- [`KAWA.Ruled.terminal_class`](examples/RuledCriterion.lean#L52)
- [`KAWA.Ruled.normalization_counterexample`](examples/RuledCorrection.lean#L34)
- [`KAWA.Blowup.time`](examples/BlowupNumerics.lean#L66)
- [`KAWA.Blowup.normalization_witness`](examples/BlowupNumerics.lean#L199)

## U4.limit · Definition · [p. 26](https://arxiv.org/pdf/1508.04823v5#page=26)

Original claim proved

- [`KAWA.IsKahlerRicciFlowOn.class_eq`](../../LeanGeometry/KahlerRicciFlow/FlowClass.lean#L120)
- [`KAWA.classTime_endpoint`](../../LeanGeometry/Geometry/Kahler/ClassRay.lean#L42)
- [`KAWA.flow_endpoint_nef`](../../LeanGeometry/KahlerRicciFlow/EndpointApprox.lean#L31)
- [`KAWA.finite_endpoint`](finite/SectionEndpoint.lean#L31)
- [`KAWA.finite_class_boundary`](finite/SectionEndpoint.lean#L76)
- [`KAWA.tendsto_finite_class`](finite/SectionEndpoint.lean#L43)
- [`KAWA.finite_class_limit_iff`](finite/SectionEndpoint.lean#L59)
- [`KAWA.not_nef_after_time`](finite/SectionBeyondTime.lean#L28)
- [`KAWA.torus_unrealizable`](finite/SectionTorus.lean#L29)
- [`KAWA.square_torus_unrealizable`](finite/SectionTorus.lean#L50)

## 4.1 · Proposition · [p. 26](https://arxiv.org/pdf/1508.04823v5#page=26)

Original claim proved

- [`KAWA.exists_coneTime_endpoint_iff`](../../LeanGeometry/Analysis/Convex/ConeTime.lean#L194)
- [`KAWA.coneTime_of_shift_mem`](../../LeanGeometry/Analysis/Convex/ConeTime.lean#L185)
- [`KAWA.proposition_4_1`](finite/SectionRealization.lean#L72)
- [`KAWA.shift_of_finite_limit`](finite/SectionRealization.lean#L23)
- [`KAWA.flow_of_positive_shift`](finite/SectionRealization.lean#L36)
- [`KAWA.shifted_lifespan`](finite/SectionEndpoint.lean#L89)
- [`KAWA.realize_finite_endpoint`](finite/SectionEndpoint.lean#L104)

## U4.noncollapsed · Definition · [p. 27](https://arxiv.org/pdf/1508.04823v5#page=27)

Partial

- [`KAWA.ricci_normalization`](../../LeanGeometry/Analysis/Convex/RayNormalization.lean#L50)
- [`KAWA.ricci_normalization_real_example`](../../LeanGeometry/Analysis/Convex/RayNormalization.lean#L94)
- [`KAWA.IsKahlerRicciFlow.continuous_volume_extension`](../../LeanGeometry/KahlerRicciFlow/Noncollapse.lean#L40)
- [`KAWA.IsKahlerRicciFlow.noncollapsed_iff_topPower_pos`](../../LeanGeometry/KahlerRicciFlow/Noncollapse.lean#L64)
- [`KAWA.IsKahlerRicciFlow.noncollapsed_iff_nefAndBig`](../../LeanGeometry/KahlerRicciFlow/NoncollapseCriterion.lean#L18)
- [`KAWA.noncollapse_at_finite_time`](finite/SectionNoncollapse.lean#L31)
- [`KAWA.finite_representative_class`](finite/SectionNoncollapse.lean#L24)
- [`KAWA.printed_endpoint_not_limit`](finite/SectionCorrection.lean#L26)
- [`KAWA.printed_class_not_nef`](finite/SectionBeyondTime.lean#L45)
- [`KAWA.Ruled.printed_volume_counterexample`](finite/SectionPrintedVolume.lean#L22)
- [`KAWA.Ruled.null_a`](finite/SectionSurfaceNull.lean#L48)

## 4.2 · Example · [p. 27](https://arxiv.org/pdf/1508.04823v5#page=27)

Original claim proved

- [`KAWA.Ruled.example_4_2`](finite/SectionExample.lean#L25)
- [`KAWA.Ruled.example_4_2_initial`](finite/SectionBlowup.lean#L83)
- [`KAWA.Ruled.example_4_2_flow`](finite/SectionBlowup.lean#L26)
- [`KAWA.Ruled.null_a`](finite/SectionSurfaceNull.lean#L48)
- [`KAWA.Ruled.exceptional_zero_mass`](finite/SectionExceptionalMass.lean#L133)
- [`KAWA.Ruled.exceptional_zero_mass_of_class`](finite/SectionAmbientClass.lean#L117)
- [`KAWA.Ruled.regularMass_ne_zero_of_meets_complement`](finite/SectionSurfaceNull.lean#L35)
- [`KAWA.regularMass`](finite/SectionSurfaceMass.lean#L72)
- [`KAWA.regularMass_zero_iff`](finite/SectionSurfaceMass.lean#L77)
- [`KAWA.surfaceNullLocus`](finite/SectionSurfaceMass.lean#L90)
- [`KAWA.analytic_surface_patch`](finite/SectionLocalEquation.lean#L282)
- [`KAWA.IsIrreducibleAnalyticSubvariety.nontrivial_iff_infinite`](finite/SectionLocalEquation.lean#L211)
- [`KAWA.Ruled.exceptional_irreducible`](finite/SectionLocalAnalytic.lean#L117)
- [`KAWA.Ruled.example_4_2_convergence`](finite/SectionExceptionalLimit.lean#L31)

## 4.3 · Theorem · [p. 27](https://arxiv.org/pdf/1508.04823v5#page=27)

Partial

- [`KAWA.ricci_normalization`](../../LeanGeometry/Analysis/Convex/RayNormalization.lean#L50)
- [`KAWA.singular_metric_on_compact`](../../LeanGeometry/KahlerRicciFlow/SingularMetric.lean#L24)
- [`KAWA.singular_terminal_potential`](../../LeanGeometry/KahlerRicciFlow/TerminalPotential.lean#L87)
- [`KAWA.printed_class_not_nef`](finite/SectionBeyondTime.lean#L45)
- [`KAWA.smooth_limit_iff_regular`](finite/SectionRegularLimit.lean#L32)
- [`KAWA.smooth_limit_of_poles`](finite/SectionRegularLimit.lean#L63)
- [`KAWA.singular_metric_limit`](finite/SectionLocalSingular.lean#L38)
- [`KAWA.Ruled.smooth_off_exceptional`](finite/SectionBlowdownLimit.lean#L27)
- [`KAWA.Ruled.noncollapsed_surface_flow`](finite/SectionSurfaceFlow.lean#L65)
- [`KAWA.CT.flow_from_model`](null/CTLogFlow.lean#L44)
- [`KAWA.CT.flow_from_covered_model`](null/CTLogFlow.lean#L93)
- [`KAWA.CT.convergence_from_barrier`](reg/RLimit.lean#L27)
- [`KAWA.CT.regular_equality_from_barrier`](reg/RLimit.lean#L49)
- [`KAWA.Mass.smooth_locus_lower`](mass/MSmooth.lean#L87)
- [`KAWA.Yau.curve_barrier`](yau/YCurveBarrier.lean#L154)
- [`KAWA.Yau.curve_integralNull_empty`](yau/YCurveBarrier.lean#L86)

## U4.projective · Step · [p. 27–28](https://arxiv.org/pdf/1508.04823v5#page=27)

Incomplete

## U4.sigma · Definition · [p. 28](https://arxiv.org/pdf/1508.04823v5#page=28)

Definition implemented

- [`KAWA.singularitySet`](../../LeanGeometry/KahlerRicciFlow/SingularitySet.lean#L23)
- [`KAWA.isClosed_singularitySet`](../../LeanGeometry/KahlerRicciFlow/SingularitySet.lean#L28)
- [`KAWA.curvatureNorm_sq_eq_sum`](../../LeanGeometry/Geometry/Kahler/CurvatureNorm.lean#L82)
- [`KAWA.curvatureComponents_change`](../../LeanGeometry/Geometry/Kahler/CurvatureChange.lean#L278)
- [`KAWA.riemannNorm`](../../LeanGeometry/Geometry/Kahler/CurvatureChange.lean#L306)
- [`KAWA.singularitySet_eq_riemannNorm`](../../LeanGeometry/KahlerRicciFlow/SingularitySet.lean#L79)

## 4.4 · Conjecture · [p. 28](https://arxiv.org/pdf/1508.04823v5#page=28)

Partial

- [`KAWA.collapsed_singularity_analytic`](finite/SectionSingularAnalytic.lean#L22)
- [`KAWA.Ruled.singularitySet_analytic_example_4_2`](finite/SectionLocalAnalytic.lean#L152)
- [`KAWA.Ruled.blowup_singular_dichotomy`](finite/SectionSingularAnalytic.lean#L32)
- [`KAWA.CT.weakModel_poles`](null/CTLogModel.lean#L100)
- [`KAWA.CT.flow_from_covered_model`](null/CTLogFlow.lean#L93)
- [`KAWA.CT.collapsed_integralNull`](reg/RFlow.lean#L49)
- [`KAWA.CT.flow_on_regular_complement`](reg/RNull.lean#L93)
- [`KAWA.Mass.chartCurrent_overlap`](mass/MOverlap.lean#L108)
- [`KAWA.Yau.curve_integralNull_empty`](yau/YCurveBarrier.lean#L86)

## 4.5 · Theorem · [p. 28](https://arxiv.org/pdf/1508.04823v5#page=28)

Partial

- [`KAWA.mem_singularitySet_of_pullback_volume_zero`](finite/SectionLocalPull.lean#L179)
- [`KAWA.tendsto_pullback_volume_endpoint`](finite/SectionPullEndpoint.lean#L37)
- [`KAWA.mem_singularitySet_of_endpoint_pullback_zero`](finite/SectionPullEndpoint.lean#L62)
- [`KAWA.singularitySet_subset_poles`](finite/SectionLocalSingular.lean#L62)
- [`KAWA.Ruled.noncollapsed_surface_flow`](finite/SectionSurfaceFlow.lean#L65)
- [`KAWA.Ruled.exceptional_limit`](finite/SectionExceptionalLimit.lean#L19)
- [`KAWA.Ruled.section_subset_singularitySet_of_period_zero`](finite/SectionLocalExceptional.lean#L82)
- [`KAWA.CT.dense_injective_mfderiv`](null/CTNormalDensity.lean#L142)
- [`KAWA.CT.analytic_noninjective_mfderiv`](null/CTNormalDensityAnalytic.lean#L78)
- [`KAWA.CT.analytic_ae_compl`](null/CTAnalyticNull.lean#L145)
- [`KAWA.CT.topPower_away`](null/CTResolvedMass.lean#L42)
- [`KAWA.CT.immersed_integral`](null/CTResolvedMass.lean#L63)
- [`KAWA.CT.image_singular_of_vanishing`](null/CTResolvedMass.lean#L92)
- [`KAWA.CT.endpoint_nonnegative`](null/CTLogFlow.lean#L56)
- [`KAWA.CT.endpoint_positive_of_finite`](null/CTLogFlow.lean#L77)
- [`KAWA.CT.flow_from_covered_model`](null/CTLogFlow.lean#L93)
- [`KAWA.CT.regular_comparison`](reg/RResolution.lean#L90)
- [`KAWA.CT.singular_of_regular_zero`](reg/RIntrinsic.lean#L89)
- [`KAWA.CT.integralNull_subset_singular`](reg/RNull.lean#L76)
- [`KAWA.CT.tendsto_regularIntegral`](reg/RFlow.lean#L59)
- [`KAWA.CT.mem_integralNull_iff_vanishing`](reg/RFlow.lean#L73)
- [`KAWA.CT.collapsed_integralNull`](reg/RFlow.lean#L49)
- [`KAWA.CT.regular_equality_from_barrier`](reg/RLimit.lean#L49)
- [`KAWA.Mass.nef_realization`](mass/MRealize.lean#L81)
- [`KAWA.Mass.smooth_locus_lower`](mass/MSmooth.lean#L87)
- [`KAWA.Yau.curve_positive`](yau/YCurveBarrier.lean#L116)

## U4.background · Definition · [p. 28](https://arxiv.org/pdf/1508.04823v5#page=28)

Counterexample and correction proved

- [`KAWA.ricci_interpolation`](../../LeanGeometry/Analysis/Convex/RayNormalization.lean#L74)
- [`KAWA.ricci_class_nonzero`](../../LeanGeometry/KahlerRicciFlow/FiniteBackground.lean#L29)
- [`KAWA.printed_background_impossible`](../../LeanGeometry/KahlerRicciFlow/FiniteBackground.lean#L37)
- [`KAWA.corrected_background`](../../LeanGeometry/KahlerRicciFlow/FiniteBackground.lean#L53)
- [`KAWA.printed_endpoint_not_limit`](finite/SectionCorrection.lean#L26)
- [`KAWA.printed_background_class`](finite/SectionEquation.lean#L56)
- [`KAWA.printed_class_not_nef`](finite/SectionBeyondTime.lean#L45)
- [`KAWA.finite_representative_class`](finite/SectionNoncollapse.lean#L24)
- [`KAWA.background_for_representative`](finite/SectionPoleBarrier.lean#L27)
- [`KAWA.Ruled.example_4_2_initial`](finite/SectionBlowup.lean#L83)
- [`KAWA.Ruled.example_4_2_flow`](finite/SectionBlowup.lean#L26)

## U4.ma · Step · [p. 28](https://arxiv.org/pdf/1508.04823v5#page=28)

Original claim proved

- [`KAWA.kahlerRicciFlow_iff_potential`](../../LeanGeometry/KahlerRicciFlow/MongeAmpere.lean#L68)
- [`KAWA.solvesKRF_iff_interval_potential`](../../LeanGeometry/KahlerRicciFlow/IntervalPotential.lean#L32)
- [`KAWA.corrected_background`](../../LeanGeometry/KahlerRicciFlow/FiniteBackground.lean#L53)
- [`KAWA.smooth_perturbed_form`](../../LeanGeometry/KahlerRicciFlow/ScalarApplication.lean#L42)
- [`KAWA.scalar_solution_is_flow`](../../LeanGeometry/KahlerRicciFlow/ScalarApplication.lean#L56)
- [`KAWA.finite_scalar_equivalence`](finite/SectionEquation.lean#L24)
- [`KAWA.finite_flow_iff_affine_scalar`](finite/SectionBoundedScalar.lean#L30)
- [`KAWA.finite_flow_iff_interpolated_scalar`](finite/SectionBoundedScalar.lean#L58)

## 4.6 · Lemma · [p. 28](https://arxiv.org/pdf/1508.04823v5#page=28)

Original claim proved

- [`KAWA.finite_time_upper`](../../LeanGeometry/KahlerRicciFlow/FiniteTime.lean#L44)
- [`KAWA.initial_scalar_bound`](../../LeanGeometry/KahlerRicciFlow/ScalarEvolution.lean#L399)
- [`KAWA.scalar_finite_time_upper`](../../LeanGeometry/KahlerRicciFlow/ScalarApplication.lean#L66)
- [`KAWA.initial_finite_time_upper`](../../LeanGeometry/KahlerRicciFlow/ScalarApplication.lean#L80)

## 4.7 · Proposition · [p. 29](https://arxiv.org/pdf/1508.04823v5#page=29)

Original claim proved

- [`KAWA.scalar_bound_of_notMem_singularitySet`](../../LeanGeometry/KahlerRicciFlow/SingularitySet.lean#L40)
- [`KAWA.scalarCurvature_abs_le_curvatureNorm`](../../LeanGeometry/Geometry/Kahler/CurvatureNorm.lean#L115)
- [`KAWA.local_metric_of_scalar_upper`](../../LeanGeometry/KahlerRicciFlow/LocalMetric.lean#L100)
- [`KAWA.singularitySet_characterizations`](finite/SectionLocalRegular.lean#L73)
- [`KAWA.smoothTerminalOn_of_scalar_upper`](finite/SectionLocalRegular.lean#L61)
- [`KAWA.notMem_singularitySet_of_smoothTerminalOn`](finite/SectionLocalCurvature.lean#L182)
- [`KAWA.local_metric_limit`](finite/SectionLocalPotential.lean#L161)
- [`KAWA.smooth_limit_iff_regular`](finite/SectionRegularLimit.lean#L32)

## U4.localBound · Step · [p. 29–30](https://arxiv.org/pdf/1508.04823v5#page=29)

Original claim proved

- [`KAWA.local_potential_speed_of_scalar_upper`](../../LeanGeometry/KahlerRicciFlow/FiniteTime.lean#L81)
- [`KAWA.local_traces_of_scalar_upper`](../../LeanGeometry/KahlerRicciFlow/LocalMetric.lean#L76)
- [`KAWA.local_metric_of_scalar_upper`](../../LeanGeometry/KahlerRicciFlow/LocalMetric.lean#L100)
- [`KAWA.local_bounds_of_scalar_upper`](finite/SectionLocalRegular.lean#L33)
- [`KAWA.local_metric_limit`](finite/SectionLocalPotential.lean#L161)

## 4.8 · Corollary · [p. 30](https://arxiv.org/pdf/1508.04823v5#page=30)

Original claim proved

- [`KAWA.endpoint_kahler_of_scalar_upper`](../../LeanGeometry/KahlerRicciFlow/LocalMetric.lean#L130)
- [`KAWA.scalar_unbounded_near`](../../LeanGeometry/KahlerRicciFlow/ScalarBlowup.lean#L67)
- [`KAWA.scalar_limsup_top`](../../LeanGeometry/KahlerRicciFlow/ScalarBlowup.lean#L96)
- [`KAWA.scalar_limsup_top_of_classTime`](../../LeanGeometry/KahlerRicciFlow/ScalarBlowup.lean#L109)
- [`KAWA.singularity_and_scalar_blowup`](../../LeanGeometry/KahlerRicciFlow/SingularitySet.lean#L69)
- [`KAWA.corollary_4_8`](finite/SectionNoncollapse.lean#L61)

## 4.9 · Theorem · [p. 31](https://arxiv.org/pdf/1508.04823v5#page=31)

Partial

- [`KAWA.Ruled.blowup_barrier`](finite/SectionBigBarrier.lean#L34)
- [`KAWA.Ruled.nef_big_boundary_ray`](finite/SectionBoundaryRay.lean#L27)
- [`KAWA.Ruled.kahler_null_empty`](finite/SectionKahlerNull.lean#L65)
- [`KAWA.Ruled.ray_barrier`](finite/SectionRayBarrier.lean#L24)
- [`KAWA.Ruled.poleLog_integrable`](finite/SectionWeightedExample.lean#L36)
- [`KAWA.Ruled.poleWeight_log_integrable`](finite/SectionPoleIntegrable.lean#L252)
- [`KAWA.Ruled.exceptional_barrier`](finite/SectionPoleBarrier.lean#L45)
- [`KAWA.Ruled.poleWeight_levi`](finite/SectionLogPole.lean#L98)
- [`KAWA.Ruled.shifted_pole_properties`](finite/SectionWeightedTransfer.lean#L46)
- [`KAWA.Ruled.null_ambient_ray`](finite/SectionNullRay.lean#L50)
- [`KAWA.LocalRegularization.PositiveCurrent.exists_regularization`](null/CTRegularSequence.lean#L46)
- [`KAWA.LocalRegularization.PositiveCurrent.exists_strict_regularization`](null/CTRegularComplex.lean#L73)
- [`KAWA.CT.exists_finite_normal_extension`](null/CTNormalFinite.lean#L43)
- [`KAWA.CT.normalCrossing_diffAt_of_restriction`](null/CTRegularTransitionWeight.lean#L87)
- [`KAWA.CT.richberg_models`](null/CTBarrier.lean#L85)
- [`KAWA.CT.exterior_of_local_products`](null/CTGluing.lean#L115)
- [`KAWA.CT.log_norm_integrable`](null/CTAnalyticIntegrable.lean#L21)
- [`KAWA.CT.weakModel_volume`](null/CTGlobalIntegrability.lean#L133)
- [`KAWA.CT.weakModel_poles`](null/CTLogModel.lean#L100)
- [`KAWA.CT.upperLevi_iff`](null/CTBarrier.lean#L37)
- [`KAWA.CT.log_barrier_properties`](null/CTBarrier.lean#L58)
- [`KAWA.CT.regularIntegral`](reg/RIntrinsic.lean#L46)
- [`KAWA.CT.integralNull`](reg/RNull.lean#L31)
- [`KAWA.CT.integralNull_class`](reg/RNull.lean#L59)
- [`KAWA.CT.regular_equality_from_barrier`](reg/RLimit.lean#L49)
- [`KAWA.Mass.nef_pairing`](mass/MOrder.lean#L93)
- [`KAWA.Mass.lamari_pairing_iff`](mass/MOrder.lean#L69)
- [`KAWA.Mass.weight_measure`](mass/MAction.lean#L78)
- [`KAWA.Mass.exists_small_shift`](mass/MSlope.lean#L34)
- [`KAWA.Mass.sharp_integral`](mass/MSharp.lean#L15)
- [`KAWA.Mass.uniform_dual_estimate`](mass/MStrict.lean#L64)
- [`KAWA.Mass.mixed_ratio_pairing`](mass/MRatioMixed.lean#L56)
- [`KAWA.Mass.ratio_realization`](mass/MRealize.lean#L89)
- [`KAWA.Mass.nef_realization`](mass/MRealize.lean#L81)
- [`KAWA.Mass.HasLocalRealization`](mass/MRealize.lean#L39)
- [`KAWA.Mass.chartCurrent_closed`](mass/MClosed.lean#L42)
- [`KAWA.Mass.chartCurrent_overlap`](mass/MOverlap.lean#L108)
- [`KAWA.Mass.trace_measure`](mass/MRepresent.lean#L29)
- [`KAWA.Mass.chartCurrent_global_potential`](mass/MDensity.lean#L113)
- [`KAWA.Mass.exists_chart_regularization`](mass/MRegular.lean#L57)
- [`KAWA.Mass.exists_coercive`](mass/MCoercive.lean#L22)
- [`KAWA.Mass.integral_mul_trace_ddC_comm`](mass/MAdjoint.lean#L30)
- [`KAWA.Mass.potential_trace_measure`](mass/MTracePotential.lean#L77)
- [`KAWA.Mass.exists_trace_ddC_add_const`](mass/MScalarRigidity.lean#L44)
- [`KAWA.Mass.eq_add_integral_of_trace_ddC_eq`](mass/MScalarRigidity.lean#L72)
- [`KAWA.Mass.representable_iff_trace`](mass/MLift.lean#L51)
- [`KAWA.Mass.levi_pairing_of_trace`](mass/MLift.lean#L92)
- [`KAWA.Mass.levi_of_smooth_contact`](mass/MContact.lean#L60)
- [`KAWA.Mass.smooth_locus_lower`](mass/MSmooth.lean#L87)
- [`KAWA.Yau.integral_contMDiff`](yau/YParam.lean#L91)
- [`KAWA.Yau.kernel_pairing`](yau/YParam.lean#L112)
- [`KAWA.Yau.upper_representative`](yau/YUpper.lean#L19)
- [`KAWA.Yau.integrated_kernel`](yau/YKernel.lean#L80)
- [`KAWA.Yau.heat_pairing_of_pos`](yau/YHeat.lean#L92)
- [`KAWA.Yau.heat_pairing`](yau/YHeat.lean#L106)
- [`KAWA.Yau.flat_minimum`](yau/YFlat.lean#L75)
- [`KAWA.Yau.density_le_at_max`](yau/YClopen.lean#L32)
- [`KAWA.Yau.self_density`](yau/YClopen.lean#L45)
- [`KAWA.Yau.multiplier_on_clopen`](yau/YClopen.lean#L51)
- [`KAWA.Yau.incompatible_density`](yau/YClopen.lean#L68)
- [`KAWA.Yau.disjoint_density_counterexample`](yau/YClopen.lean#L95)
- [`KAWA.Yau.strict_max_limit`](yau/YStrict.lean#L20)
- [`KAWA.Yau.subseq_of_equicontinuous`](yau/YCompact.lean#L15)
- [`KAWA.Yau.weak_limit`](yau/YWeakLimit.lean#L35)
- [`KAWA.Yau.positive_near`](yau/YPositive.lean#L22)
- [`KAWA.Yau.heat_density_of_pos`](yau/YDensity.lean#L51)
- [`KAWA.Yau.heat_density`](yau/YDensity.lean#L59)
- [`KAWA.Yau.smoothed_lower`](yau/YLone.lean#L95)
- [`KAWA.Yau.potential_l1_of_trace_lower`](yau/YLone.lean#L114)
- [`KAWA.Yau.potential_l1`](yau/YLone.lean#L138)
- [`KAWA.Yau.density_mass`](yau/YUnique.lean#L31)
- [`KAWA.Yau.mass_positive`](yau/YUnique.lean#L37)
- [`KAWA.Yau.multiplier_eq`](yau/YUnique.lean#L46)
- [`KAWA.Yau.metric_unique`](yau/YUnique.lean#L57)
- [`KAWA.Yau.prescribed_unique`](yau/YUnique.lean#L90)
- [`KAWA.Yau.heat_approximation`](yau/YApprox.lean#L92)
- [`KAWA.Yau.maximum_mass`](yau/YMean.lean#L68)
- [`KAWA.Yau.curve_relativeDet`](yau/YCurve.lean#L54)
- [`KAWA.Yau.curve_kahler_of_trace`](yau/YCurve.lean#L65)
- [`KAWA.Yau.curve_prescribed`](yau/YCurve.lean#L79)
- [`KAWA.Yau.curve_ratio_realization`](yau/YCurve.lean#L120)
- [`KAWA.Yau.log_derivative`](yau/YLinear.lean#L42)
- [`KAWA.Yau.normalized_trace_unique`](yau/YLinear.lean#L60)
- [`KAWA.Yau.normalized_log_derivative_unique`](yau/YLinear.lean#L106)
- [`KAWA.Yau.log_ratio`](yau/YTrace.lean#L31)
- [`KAWA.Yau.elliptic_log_trace`](yau/YTrace.lean#L47)
- [`KAWA.Yau.reverse_at_max`](yau/YTrace.lean#L61)
- [`KAWA.Yau.trace_estimate`](yau/YTrace.lean#L86)
- [`KAWA.Yau.curve_integralNull_empty`](yau/YCurveBarrier.lean#L86)
- [`KAWA.Yau.curve_positive`](yau/YCurveBarrier.lean#L116)
- [`KAWA.Yau.curve_barrier`](yau/YCurveBarrier.lean#L154)
- [`KAWA.Yau.smooth_centered`](yau/YBalance.lean#L34)
- [`KAWA.Yau.balance`](yau/YBalance.lean#L52)
- [`KAWA.Yau.prescribed_iff_normalized`](yau/YNormalize.lean#L95)
- [`KAWA.Yau.bounded_smooth`](yau/YPath.lean#L30)
- [`KAWA.Yau.ricci_path`](yau/YPath.lean#L36)
- [`KAWA.Yau.path_log_bound`](yau/YPath.lean#L53)
- [`KAWA.Yau.path_trace`](yau/YPath.lean#L80)
- [`KAWA.Yau.to_withBot`](yau/YBot.lean#L28)
- [`KAWA.Yau.solve_with_mass`](yau/YTest.lean#L31)
- [`KAWA.Yau.test_decomposition`](yau/YTest.lean#L50)
- [`KAWA.Yau.weak_convergence`](yau/YTest.lean#L65)
- [`KAWA.Yau.integrated_balance`](yau/YUnit.lean#L29)
- [`KAWA.Yau.equicontinuous_of_kernel`](yau/YEquicont.lean#L30)
- [`KAWA.Yau.exp_lower`](yau/YExp.lean#L29)
- [`KAWA.Yau.path_limit`](yau/YLimit.lean#L65)
- [`KAWA.Yau.normalized_path_limit`](yau/YLimit.lean#L100)
- [`KAWA.Yau.direct_path_closure`](yau/YLimit.lean#L129)
- [`KAWA.Yau.normalize_max`](yau/YOsc.lean#L30)
- [`KAWA.Yau.osc_of_exp_mass`](yau/YOsc.lean#L55)
- [`KAWA.Yau.path_scale`](yau/YScale.lean#L29)
- [`KAWA.Yau.density_of_lower`](yau/YScale.lean#L63)
- [`KAWA.Yau.RepresentsCurrent`](yau/YCurrent.lean#L35)
- [`KAWA.Yau.HasGlobalPotential`](yau/YCurrent.lean#L72)
- [`KAWA.Yau.identify_potential`](yau/YCurrent.lean#L76)
- [`KAWA.Yau.approximate_from_densities`](yau/YSolveApprox.lean#L30)
- [`KAWA.Yau.weak_poisson_ereal`](yau/YWeak.lean#L35)
- [`KAWA.Yau.weak_poisson`](yau/YWeak.lean#L49)
- [`KAWA.Yau.reverse_log`](yau/YEquivalence.lean#L29)
- [`KAWA.Yau.equivalent_of_osc`](yau/YEquivalence.lean#L49)
- [`KAWA.Yau.compare_at_contact`](yau/YCompare.lean#L29)
- [`KAWA.Yau.strict_upper`](yau/YCompare.lean#L51)
- [`KAWA.Yau.upper_at_smooth_germ`](yau/YGerm.lean#L44)
- [`KAWA.Yau.RepresentsCurrent.upper_of_germ`](yau/YGerm.lean#L73)
- [`KAWA.Yau.RepresentsCurrent.upper_of_log`](yau/YGerm.lean#L99)
- [`KAWA.Yau.mixed_convergence`](yau/YDistribution.lean#L32)
- [`KAWA.Yau.exponential_control`](yau/YControl.lean#L29)
- [`KAWA.Yau.trace_to_matrix`](yau/YMatrix.lean#L27)
- [`KAWA.Yau.inverse_trace_to_matrix`](yau/YMatrix.lean#L36)
- [`KAWA.Yau.uniform_upper`](yau/YContact.lean#L30)
- [`KAWA.Yau.kahler_of_chart_bound`](yau/YContact.lean#L61)
- [`KAWA.Yau.smooth_uniform_solution`](yau/YContact.lean#L82)
- [`KAWA.Yau.global_of_local`](yau/YGlobal.lean#L33)
- [`KAWA.Yau.nef_potential`](yau/YGlobal.lean#L40)
- [`KAWA.Yau.ratio_potential`](yau/YGlobal.lean#L46)
- [`KAWA.Yau.curve_ratio_potential`](yau/YGlobal.lean#L64)
- [`KAWA.Yau.path_oscillation`](yau/YCZero.lean#L30)
- [`KAWA.Yau.path_equivalence`](yau/YCZero.lean#L51)
- [`KAWA.Yau.strict_lower`](yau/YBelow.lean#L29)
- [`KAWA.Yau.smooth_approximation`](yau/YRegular.lean#L33)
- [`KAWA.Yau.RepresentsCurrent.smooth_approximation`](yau/YRegular.lean#L49)
- [`KAWA.Yau.path_matrix_equivalence`](yau/YClosure.lean#L41)
- [`KAWA.Yau.normalized_path_closure`](yau/YClosure.lean#L58)
- [`KAWA.Yau.equicontinuous_of_trace`](yau/YPrecompact.lean#L33)
- [`KAWA.Yau.path_subsequence`](yau/YPrecompact.lean#L62)
- [`KAWA.Yau.path_smooth_limit`](yau/YStability.lean#L41)
- [`KAWA.Yau.path_upper_limit`](yau/YStability.lean#L62)
- [`KAWA.Yau.uniform_lower`](yau/YBoth.lean#L30)
- [`KAWA.Yau.path_test_limit`](yau/YBoth.lean#L61)
- [`KAWA.Elliptic.positive_slices_global`](ell/EAllCharts.lean#L67)
- [`KAWA.Elliptic.atlas_forcing`](ell/EAtlas.lean#L42)
- [`KAWA.Elliptic.augment_gradient`](ell/EAugment.lean#L62)
- [`KAWA.Elliptic.translated_test`](ell/ETranslateTest.lean#L30)
- [`KAWA.Elliptic.frozen_residual`](ell/EFormula.lean#L35)
- [`KAWA.Elliptic.path_trace_coercive`](ell/ECoercive.lean#L64)
- [`KAWA.Elliptic.hessian_coercive_near_zero`](ell/ECoercivity.lean#L21)
- [`KAWA.Elliptic.contMDiff_of_uniform_limit`](ell/ECompact.lean#L34)
- [`KAWA.Elliptic.isClosed_path_of_local_bounds`](ell/ECompact.lean#L80)
- [`KAWA.Elliptic.square_energy`](ell/ESquareEnergy.lean#L20)
- [`KAWA.Elliptic.coordinate_block`](ell/ECoordinateBlock.lean#L69)
- [`KAWA.Elliptic.smooth_of_linearized_system`](ell/EHigher.lean#L45)
- [`KAWA.Elliptic.slice_modulus`](ell/EGradient.lean#L92)
- [`KAWA.Elliptic.integral_fderiv_mul_swap`](ell/ENullForm.lean#L93)
- [`KAWA.Elliptic.trace_inverse_bound`](ell/EHeat.lean#L102)
- [`KAWA.Elliptic.normalized_trace_bound`](ell/EHeat.lean#L135)
- [`KAWA.Elliptic.normalized_trace_unique_bound`](ell/EHeat.lean#L152)
- [`KAWA.Elliptic.rebase_density`](ell/ERealizeData.lean#L40)
- [`KAWA.Elliptic.time_factor_norm`](ell/ETime.lean#L53)
- [`KAWA.Elliptic.open_by_corrections`](ell/ESeq.lean#L21)
- [`KAWA.Elliptic.jet_constraint`](ell/EJetConstraint.lean#L32)
- [`KAWA.Elliptic.real_log_variation`](ell/ELogSymbol.lean#L20)
- [`KAWA.Elliptic.smooth_log_matrix`](ell/ELogSymbol.lean#L42)
- [`KAWA.Elliptic.potentialTime_eq_of_time_mul`](ell/ELift.lean#L73)
- [`KAWA.Elliptic.exists_time_mul`](ell/ELift.lean#L147)
- [`KAWA.Elliptic.log_slice_smooth`](ell/ELog.lean#L53)
- [`KAWA.Elliptic.connectionFrameLaplacian_static`](ell/ESpatial.lean#L39)
- [`KAWA.Elliptic.complexLaplacian_calabi_static`](ell/ESpatial.lean#L55)
- [`KAWA.Elliptic.complexLaplacian_calabi_lower`](ell/ESpatial.lean#L87)
- [`KAWA.Elliptic.ricci_jet_bound`](ell/ERicciJet.lean#L56)
- [`KAWA.Elliptic.ricci_terms_lower`](ell/ERicciBound.lean#L46)
- [`KAWA.Elliptic.exists_slice`](ell/EProject.lean#L30)
- [`KAWA.Elliptic.exists_unit_forcing`](ell/EProject.lean#L70)
- [`KAWA.Elliptic.graph_limit_chart`](ell/EGraphLimit.lean#L68)
- [`KAWA.Elliptic.graph_path_limit`](ell/EGraphLimit.lean#L100)
- [`KAWA.Elliptic.calabi_max_bound`](ell/EMax.lean#L43)
- [`KAWA.Elliptic.forall_Icc_of_closed_of_eventually`](ell/EContinueStep.lean#L23)
- [`KAWA.Elliptic.add_log_correction`](ell/EContinueStep.lean#L63)
- [`KAWA.Elliptic.derivative_of_constant_pairing`](ell/EDifferentiate.lean#L28)
- [`KAWA.Elliptic.gradient_block`](ell/EGradientBlock.lean#L65)
- [`KAWA.Elliptic.regular_image`](ell/EIteration.lean#L18)
- [`KAWA.Elliptic.realLevi`](ell/ELeviSymbol.lean#L27)
- [`KAWA.Elliptic.realLevi_comp`](ell/ELeviSymbol.lean#L32)
- [`KAWA.Elliptic.realLevi_trace`](ell/ELeviSymbol.lean#L44)
- [`KAWA.Elliptic.chartHeat_time_mul`](ell/ETrace.lean#L35)
- [`KAWA.Elliptic.path_calabi_lower`](ell/ELower.lean#L88)
- [`KAWA.Elliptic.residual_slice`](ell/EResidual.lean#L62)
- [`KAWA.Elliptic.linearize_autonomous`](ell/EAutonomous.lean#L27)
- [`KAWA.Elliptic.smooth_autonomous`](ell/EAutonomous.lean#L61)
- [`KAWA.Elliptic.time_interpolation`](ell/EInverse.lean#L58)
- [`KAWA.Elliptic.heat_lift_eq`](ell/EInverse.lean#L76)
- [`KAWA.Elliptic.elliptic_inverse_bound`](ell/EInverse.lean#L109)
- [`KAWA.Elliptic.path_calabi`](ell/ECalabi.lean#L32)
- [`KAWA.Elliptic.path_metric_first`](ell/ECalabi.lean#L45)
- [`KAWA.Elliptic.smoothEnd`](ell/ERegular.lean#L34)
- [`KAWA.Elliptic.fixedData`](ell/ERegular.lean#L38)
- [`KAWA.Elliptic.smoothEnd_zero`](ell/ERegular.lean#L42)
- [`KAWA.Elliptic.smoothEnd_add`](ell/ERegular.lean#L46)
- [`KAWA.Elliptic.fixedData_sub`](ell/ERegular.lean#L52)
- [`KAWA.Elliptic.maps_regular`](ell/ERegular.lean#L59)
- [`KAWA.Elliptic.smooth_of_constraint`](ell/EConstraint.lean#L29)
- [`KAWA.Elliptic.forcing_cauchy`](ell/EForce.lean#L56)
- [`KAWA.Elliptic.path_trace_subsequence`](ell/ETraceCompact.lean#L164)
- [`KAWA.Elliptic.fixed_inverse`](ell/EFixed.lean#L39)
- [`KAWA.Elliptic.block_positive`](ell/EBlock.lean#L28)
- [`KAWA.Elliptic.add_weak_corrections`](ell/EBlock.lean#L72)
- [`KAWA.Elliptic.lift_norm`](ell/ECauchy.lean#L45)
- [`KAWA.Elliptic.lift_cauchy`](ell/ECauchy.lean#L82)
- [`KAWA.Elliptic.trace_forcing_cauchy`](ell/ETraceLift.lean#L35)
- [`KAWA.Elliptic.solve_near`](ell/ESolve.lean#L38)
- [`KAWA.Elliptic.smooth_of_trace_constraint`](ell/ETraceSystem.lean#L28)
- [`KAWA.Elliptic.graph_path_compact`](ell/EGraphCompact.lean#L40)
- [`KAWA.Elliptic.local_log_ball`](ell/EOpen.lean#L36)
- [`KAWA.Elliptic.local_log_solution`](ell/EOpen.lean#L72)
- [`KAWA.Elliptic.symbol_frame`](ell/EFrame.lean#L32)
- [`KAWA.Elliptic.path_subsequence_two`](ell/ELimit.lean#L39)
- [`KAWA.Elliptic.path_limit_two`](ell/ELimit.lean#L72)
- [`KAWA.Elliptic.path_exists_of_local_bounds`](ell/EContinue.lean#L33)
- [`KAWA.Elliptic.LocallyHolderHessian`](ell/EHolder.lean#L38)
- [`KAWA.Elliptic.terminal_hessian`](ell/EHolder.lean#L64)
- [`KAWA.Elliptic.smooth_real_equation`](ell/ERealEquation.lean#L69)
- [`KAWA.Elliptic.isClosed_path_of_regular`](ell/EClosed.lean#L31)
- [`KAWA.Elliptic.path_exists_of_regular`](ell/EClosed.lean#L61)
- [`KAWA.Elliptic.prescribed_of_bounds_regular`](ell/ERealize.lean#L46)
- [`KAWA.Elliptic.normalized_of_bounds_regular`](ell/ERealize.lean#L78)
- [`KAWA.Elliptic.ratio_realization_of_bounds_regular`](ell/ERealize.lean#L103)
- [`KAWA.Elliptic.hessian_chart`](ell/EHessianChart.lean#L43)
- [`KAWA.Elliptic.path_subsequence_holder`](ell/EHolderLimit.lean#L38)
- [`KAWA.Elliptic.path_limit_holder`](ell/EHolderLimit.lean#L74)
- [`KAWA.Elliptic.local_log_holder`](ell/EHolderOpen.lean#L35)
- [`KAWA.Elliptic.smooth_real_local`](ell/ERealLocal.lean#L50)
- [`KAWA.Elliptic.prescribed_of_regular`](ell/ERealizeSmooth.lean#L38)
- [`KAWA.Elliptic.normalized_of_regular`](ell/ERealizeSmooth.lean#L62)
- [`KAWA.Elliptic.ratio_realization_of_regular`](ell/ERealizeSmooth.lean#L78)
- [`KAWA.Elliptic.isClosed_path_of_holder_regular`](ell/EHolderPath.lean#L31)
- [`KAWA.Elliptic.path_exists_of_holder_regular`](ell/EHolderPath.lean#L62)
- [`KAWA.Elliptic.log_equation_regular`](ell/ELogEquation.lean#L32)
- [`KAWA.Elliptic.strict_trace_approximation`](ell/EStrict.lean#L365)
- [`KAWA.Elliptic.ratio_potential_of_regular`](ell/EStrict.lean#L405)
- [`KAWA.Elliptic.prescribed_of_holder_regular`](ell/EHolderVolume.lean#L38)
- [`KAWA.Elliptic.normalized_of_holder_regular`](ell/EHolderVolume.lean#L63)
- [`KAWA.Elliptic.ratio_realization_of_holder_regular`](ell/EHolderVolume.lean#L80)
- [`KAWA.Elliptic.kahler_regular`](ell/ERegularity.lean#L31)
- [`KAWA.Elliptic.ratio_potential_of_holder_regular`](ell/EStrictRatio.lean#L38)
- [`KAWA.Elliptic.ratio_approximation_of_holder_regular`](ell/EStrictRatio.lean#L56)
- [`KAWA.Elliptic.local_log_smooth`](ell/ESmoothPath.lean#L33)
- [`KAWA.Elliptic.path_limit_smooth`](ell/ESmoothPath.lean#L45)
- [`KAWA.Elliptic.smooth_path`](ell/ESmoothPath.lean#L61)
- [`KAWA.Elliptic.prescribed_volume`](ell/EYau.lean#L41)
- [`KAWA.Elliptic.normalized_volume`](ell/EYau.lean#L50)
- [`KAWA.Elliptic.ratio_realization`](ell/EYau.lean#L59)
- [`KAWA.Elliptic.ratio_potential`](ell/EYau.lean#L68)
- [`KAWA.Elliptic.ratio_approximation`](ell/EYau.lean#L78)
- [`KAWA.CT.perfect_of_positive_regularPart`](locus/ENoIsolated.lean#L31)
- [`KAWA.CT.integralNull_no_isolated`](locus/ENoIsolated.lean#L47)
- [`KAWA.CT.integralNull_preperfect`](locus/ENoIsolated.lean#L58)
- [`KAWA.CT.holomorphicPullClass_nef`](locus/EPullNef.lean#L49)
- [`KAWA.CT.holomorphicPull_nef`](locus/EPullNef.lean#L66)
- [`KAWA.CT.strict_on_resolution`](locus/EResolvedCurrent.lean#L37)
- [`KAWA.CT.exists_convex_cut`](poles/ECut.lean#L21)
- [`KAWA.CT.convex_cut_tail`](poles/ECut.lean#L45)
- [`KAWA.CT.levi_cut`](poles/ELeviCut.lean#L39)
- [`KAWA.CT.levi_cut_sub`](poles/ELeviCut.lean#L53)
- [`KAWA.CT.uniform_patch_integral`](poles/EPatchMass.lean#L40)
- [`KAWA.CT.smooth_cut_potential`](poles/ECutSmooth.lean#L28)
- [`KAWA.CT.cut_bound`](poles/ECutBound.lean#L45)
- [`KAWA.CT.positive_of_patch`](poles/EPositivePatch.lean#L30)
- [`KAWA.CT.strict_superlevel`](poles/ESuperlevel.lean#L31)
- [`KAWA.CT.image_poles_of_top_zero`](poles/EBarrierPoles.lean#L37)
- [`KAWA.CT.poles_of_regular_zero`](poles/EBarrierPoles.lean#L66)
- [`KAWA.CT.integralNull_subset_poles`](poles/EBarrierPoles.lean#L84)
- [`KAWA.CT.current_off_poles`](poles/ECurrentPoles.lean#L28)
- [`KAWA.CT.null_poles_of_current`](poles/ECurrentPoles.lean#L49)
- [`KAWA.CT.null_poles_of_log_current`](poles/ECurrentPoles.lean#L60)
- [`KAWA.CT.volume_of_minorant`](glue/EAbove.lean#L29)
- [`KAWA.CT.levi_shift`](glue/EBlendLevi.lean#L20)
- [`KAWA.CT.levi_blend`](glue/EBlendLevi.lean#L30)
- [`KAWA.CT.exists_smooth_pair`](glue/EMaxBot.lean#L78)
- [`KAWA.CT.ChartLower`](glue/EPairJet.lean#L20)
- [`KAWA.CT.pair_jet`](glue/EPairJet.lean#L34)
- [`KAWA.CT.RegularBound`](glue/EPair.lean#L25)
- [`KAWA.CT.regularBound_of_model`](glue/EPair.lean#L32)
- [`KAWA.CT.RegularBound.smooth`](glue/EPair.lean#L43)
- [`KAWA.CT.RegularBound.pair`](glue/EPair.lean#L55)
- [`KAWA.CT.RegularBound.finite_inter`](glue/EPair.lean#L70)
- [`KAWA.CT.finite_log_barrier`](glue/EFinitePoles.lean#L33)
- [`KAWA.CT.compact_regular_barrier`](glue/ECompactPoles.lean#L28)
- [`KAWA.CT.kahler_of_pointwise_currents`](glue/ECompactPoles.lean#L66)

## U4.barrier · Step · [p. 31](https://arxiv.org/pdf/1508.04823v5#page=31)

Original claim proved

- [`KAWA.singular_normalization`](../../LeanGeometry/Analysis/PDE/SingularNormalization.lean#L65)
- [`KAWA.singular_normalized_weight`](../../LeanGeometry/Analysis/PDE/SingularNormalization.lean#L91)
- [`KAWA.singular_shift_integrable`](../../LeanGeometry/Analysis/PDE/SingularNormalization.lean#L113)
- [`KAWA.singular_weight_hessian`](../../LeanGeometry/KahlerRicciFlow/BarrierWeight.lean#L26)
- [`KAWA.printed_barrier_matrix_counterexample`](../../LeanGeometry/KahlerRicciFlow/BarrierHessian.lean#L26)
- [`KAWA.barrier_hessian_corrected`](../../LeanGeometry/KahlerRicciFlow/BarrierHessian.lean#L52)
- [`KAWA.barrier_hessian_stable`](../../LeanGeometry/KahlerRicciFlow/BarrierHessian.lean#L67)

## U4.loci · Step · [p. 31](https://arxiv.org/pdf/1508.04823v5#page=31)

Incomplete

## 4.10 · Lemma · [p. 31](https://arxiv.org/pdf/1508.04823v5#page=31)

Original claim proved

- [`KAWA.scalar_singular_speed_volume`](../../LeanGeometry/KahlerRicciFlow/SingularApplication.lean#L29)
- [`KAWA.singular_speed_volume`](../../LeanGeometry/KahlerRicciFlow/SingularSpeed.lean#L62)
- [`KAWA.singular_speed_comparison`](../../LeanGeometry/KahlerRicciFlow/SingularComparison.lean#L39)
- [`KAWA.singular_parabolic_maximum`](../../LeanGeometry/Analysis/PDE/SingularMaximum.lean#L108)
- [`KAWA.potential_speed_lower_iff_volume_lower`](../../LeanGeometry/KahlerRicciFlow/SpeedVolume.lean#L105)

## 4.11 · Lemma · [p. 32](https://arxiv.org/pdf/1508.04823v5#page=32)

Original claim proved

- [`KAWA.scalar_singular_trace`](../../LeanGeometry/KahlerRicciFlow/SingularApplication.lean#L67)
- [`KAWA.singular_trace_bound`](../../LeanGeometry/KahlerRicciFlow/SingularTrace.lean#L37)

## 4.12 · Conjecture · [p. 33](https://arxiv.org/pdf/1508.04823v5#page=33)

Partial

- [`KAWA.ScalarPotentialLower`](finite/SectionBoundedPotential.lean#L31)
- [`KAWA.scalar_lower_of_semipositive`](finite/SectionBoundedSemipositive.lean#L50)
- [`KAWA.curve_potential_bounds`](finite/SectionBoundedExamples.lean#L65)
- [`KAWA.SphereProduct.product_potential_bounds`](finite/SectionBoundedExamples.lean#L93)
- [`KAWA.Ruled.blowup_potential_bounds`](finite/SectionBoundedExamples.lean#L128)
- [`KAWA.fibration_scalar_lower`](finite/SectionCollapsePotential.lean#L43)

## 4.13 · Conjecture · [p. 33](https://arxiv.org/pdf/1508.04823v5#page=33)

Partial

- [`KAWA.HasBoundedPotential`](finite/SectionBoundedPotential.lean#L44)
- [`KAWA.HasSemipositiveRepresentative.bounded`](finite/SectionBoundedSemipositive.lean#L33)
- [`KAWA.curve_semipositive_of_nef`](finite/SectionBoundedExamples.lean#L32)
- [`KAWA.SphereProduct.product_semipositive_of_nef`](finite/SectionBoundedExamples.lean#L77)
- [`KAWA.Ruled.blowup_semipositive_of_nef`](finite/SectionBoundedExamples.lean#L104)
- [`KAWA.bounded_potential_of_holomorphic_pull`](finite/SectionCollapsePotential.lean#L26)

## U4.bounded · Step · [p. 33](https://arxiv.org/pdf/1508.04823v5#page=33)

Partial

- [`KAWA.BoundedApprox`](../../LeanGeometry/KahlerRicciFlow/BoundedPotential.lean#L29)
- [`KAWA.boundedApprox_iff_weak`](../../LeanGeometry/KahlerRicciFlow/BoundedPotential.lean#L35)
- [`KAWA.BoundedApprox.congr`](../../LeanGeometry/KahlerRicciFlow/BoundedPotential.lean#L70)
- [`KAWA.BoundedApprox.change_reference`](../../LeanGeometry/KahlerRicciFlow/BoundedPotential.lean#L147)
- [`KAWA.BoundedApprox.nef`](../../LeanGeometry/KahlerRicciFlow/BoundedPotential.lean#L83)
- [`KAWA.bounded_approx_of_semipositive_rep`](../../LeanGeometry/KahlerRicciFlow/BoundedPotential.lean#L125)
- [`KAWA.hasBoundedPotential_iff`](finite/SectionBoundedPotential.lean#L51)
- [`KAWA.hasBoundedPotential_congr`](finite/SectionBoundedPotential.lean#L57)
- [`KAWA.HasSemipositiveRepresentative.bounded`](finite/SectionBoundedSemipositive.lean#L33)

## U4.basefree · Step · [p. 33](https://arxiv.org/pdf/1508.04823v5#page=33)

Incomplete

## 4.14 · Proposition · [p. 33](https://arxiv.org/pdf/1508.04823v5#page=33)

Original claim proved

- [`KAWA.bounded_approx_of_lower`](../../LeanGeometry/KahlerRicciFlow/BoundedPotential.lean#L95)
- [`KAWA.lower_of_bounded_approx`](../../LeanGeometry/KahlerRicciFlow/ApproxBarrier.lean#L64)
- [`KAWA.bounded_approx_iff_flow_lower`](../../LeanGeometry/KahlerRicciFlow/EndpointApprox.lean#L22)
- [`KAWA.flow_endpoint_nef`](../../LeanGeometry/KahlerRicciFlow/EndpointApprox.lean#L31)
- [`KAWA.flow_lower_of_conjecture413`](../../LeanGeometry/KahlerRicciFlow/EndpointApprox.lean#L51)
- [`KAWA.scalar_lower_of_conjecture413`](../../LeanGeometry/KahlerRicciFlow/ScalarApplication.lean#L95)
- [`KAWA.proposition_4_14`](finite/SectionBoundedEquivalence.lean#L72)
- [`KAWA.proposition_4_14_maximal`](finite/SectionBoundedEquivalence.lean#L84)
- [`KAWA.proposition_4_14_universal`](finite/SectionBoundedEquivalence.lean#L98)
- [`KAWA.bounded_potential_of_maximal_estimate`](finite/SectionBoundedEquivalence.lean#L26)
- [`KAWA.scalar_estimate_of_bounded_potentials`](finite/SectionBoundedEquivalence.lean#L49)

## 4.15 · Proposition · [p. 34](https://arxiv.org/pdf/1508.04823v5#page=34)

Original claim proved

- [`KAWA.scalar_singular_potential`](../../LeanGeometry/KahlerRicciFlow/SingularApplication.lean#L95)
- [`KAWA.singular_potential_lower`](../../LeanGeometry/KahlerRicciFlow/SingularPotential.lean#L52)
- [`KAWA.weighted_barrier_of_nef`](../../LeanGeometry/KahlerRicciFlow/WeightedBarrier.lean#L103)
- [`KAWA.Ruled.weighted_ricci_obstruction`](finite/SectionWeightedRicci.lean#L27)

## U4.weighted · Step · [p. 34](https://arxiv.org/pdf/1508.04823v5#page=34)

Counterexample and correction proved

- [`KAWA.printed_weighted_matrix_counterexample`](../../LeanGeometry/KahlerRicciFlow/WeightedBarrier.lean#L29)
- [`KAWA.weighted_matrix_lower`](../../LeanGeometry/KahlerRicciFlow/WeightedBarrier.lean#L69)
- [`KAWA.weighted_barrier_of_nef`](../../LeanGeometry/KahlerRicciFlow/WeightedBarrier.lean#L103)
- [`KAWA.weighted_barrier_recover`](../../LeanGeometry/KahlerRicciFlow/WeightedBarrier.lean#L153)
- [`KAWA.Ruled.weighted_ricci_obstruction`](finite/SectionWeightedRicci.lean#L27)
- [`KAWA.Ruled.weighted_example_4_2`](finite/SectionWeightedExample.lean#L47)
- [`KAWA.Ruled.weighted_pole_obstruction`](finite/SectionWeightedObstruction.lean#L95)
- [`KAWA.Ruled.shifted_weighted_levi`](finite/SectionWeightedTransfer.lean#L99)

## 4.16 · Conjecture · [p. 35](https://arxiv.org/pdf/1508.04823v5#page=35)

Incomplete

## 4.17 · Conjecture · [p. 35](https://arxiv.org/pdf/1508.04823v5#page=35)

Incomplete

## U4.continue · Conjecture · [p. 35–36](https://arxiv.org/pdf/1508.04823v5#page=35)

Incomplete

## U4.collapsed · Step · [p. 36](https://arxiv.org/pdf/1508.04823v5#page=36)

Original claim proved

- [`KAWA.IsKahlerRicciFlow.collapsed_iff_topPower_zero`](../../LeanGeometry/KahlerRicciFlow/Noncollapse.lean#L92)
- [`KAWA.flow_endpoint_nef`](../../LeanGeometry/KahlerRicciFlow/EndpointApprox.lean#L31)
- [`KAWA.collapsed_finite_time`](finite/SectionCollapse.lean#L121)
- [`KAWA.collapsed_scalar_unbounded_near`](finite/SectionCollapse.lean#L84)
- [`KAWA.singularitySet_eq_univ_of_collapse`](finite/SectionCollapse.lean#L107)
- [`KAWA.collapsed_iff_volume_tendsto_zero`](finite/SectionCollapse.lean#L136)
- [`KAWA.projective_line_collapse`](finite/SectionCollapseExamples.lean#L46)
- [`KAWA.SphereProduct.product_collapse`](finite/SectionCollapseExamples.lean#L67)
- [`KAWA.Ruled.blowup_collapse`](finite/SectionCollapseExamples.lean#L83)
- [`KAWA.CT.integralNull_of_zero`](reg/RFlow.lean#L31)
- [`KAWA.CT.collapsed_integralNull`](reg/RFlow.lean#L49)

## U4.fano · Definition · [p. 36](https://arxiv.org/pdf/1508.04823v5#page=36)

Incomplete

## 4.18 · Conjecture · [p. 36](https://arxiv.org/pdf/1508.04823v5#page=36)

Partial

- [`KAWA.collapse_of_fibration_class`](finite/SectionCollapseFibration.lean#L114)
- [`KAWA.collapse_of_local_pullback`](finite/SectionCollapseFibration.lean#L65)

## U4.fanoIf · Step · [p. 36](https://arxiv.org/pdf/1508.04823v5#page=36)

Partial

- [`KAWA.holomorphicPull`](finite/SectionCollapsePullback.lean#L170)
- [`KAWA.holomorphicPullClass`](finite/SectionCollapsePullback.lean#L252)
- [`KAWA.holomorphicPull_ddC`](finite/SectionCollapsePullback.lean#L212)
- [`KAWA.nef_and_zero_of_local_pullback`](finite/SectionCollapseFibration.lean#L33)
- [`KAWA.collapse_of_fibration_class`](finite/SectionCollapseFibration.lean#L114)
- [`KAWA.collapse_of_local_pullback`](finite/SectionCollapseFibration.lean#L65)

## U4.fanoOnlyIf · Step · [p. 36](https://arxiv.org/pdf/1508.04823v5#page=36)

Incomplete

## U4.fanoMetric · Conjecture · [p. 37](https://arxiv.org/pdf/1508.04823v5#page=37)

Incomplete

## 4.19 · Conjecture · [p. 37](https://arxiv.org/pdf/1508.04823v5#page=37)

Incomplete

## U4.extinction · Definition · [p. 37](https://arxiv.org/pdf/1508.04823v5#page=37)

Original claim proved

- [`KAWA.ghDist_point`](finite/SectionExtinction.lean#L15)
- [`KAWA.ghClose_point_iff`](finite/SectionPoint.lean#L13)
- [`KAWA.extinction_iff_GH`](finite/SectionExtinction.lean#L44)
- [`KAWA.extinction_at_terminal`](finite/SectionPoint.lean#L28)

## U4.extinctionCases · Step · [p. 37](https://arxiv.org/pdf/1508.04823v5#page=37)

Incomplete

## U4.extinctionCollapse · Step · [p. 37](https://arxiv.org/pdf/1508.04823v5#page=37)

Incomplete

## U4.fanoExtinction · Step · [p. 37](https://arxiv.org/pdf/1508.04823v5#page=37)

Incomplete

## U5.long · Definition · [p. 37](https://arxiv.org/pdf/1508.04823v5#page=37)

Partial

- [`KAWA.IsKahlerRicciFlowOn.nef_of_immortal`](../../LeanGeometry/KahlerRicciFlow/FlowClass.lean#L160)
- [`KAWA.classTime_eq_top_iff_neg_firstChern_nef`](../../LeanGeometry/KahlerRicciFlow/FlowClass.lean#L25)

## 5.1 · Theorem · [p. 38](https://arxiv.org/pdf/1508.04823v5#page=38)

Incomplete

## U5.caoRate · Step · [p. 38](https://arxiv.org/pdf/1508.04823v5#page=38)

Incomplete

## 5.2 · Theorem · [p. 38](https://arxiv.org/pdf/1508.04823v5#page=38)

Partial

- [`KAWA.negative_einstein_unique`](../../LeanGeometry/Geometry/Kahler/NegativeEinstein.lean#L50)
- [`KAWA.normalized_flow_iff`](../../LeanGeometry/KahlerRicciFlow/NormalizedFlow.lean#L73)
- [`KAWA.rescaled_limit_iff`](../../LeanGeometry/KahlerRicciFlow/RescaledLimit.lean#L90)
- [`KAWA.negative_class_potentials`](../../LeanGeometry/KahlerRicciFlow/NegativeClass.lean#L335)
- [`KAWA.negative_uniform_convergence`](../../LeanGeometry/KahlerRicciFlow/NegativeClass.lean#L378)
- [`KAWA.negative_uniform_rescaled`](../../LeanGeometry/KahlerRicciFlow/NegativeClass.lean#L460)
- [`KAWA.negative_normalized_speed_lower`](../../LeanGeometry/KahlerRicciFlow/NegativeMass.lean#L107)
- [`KAWA.negative_normalized_speed_tendsto`](../../LeanGeometry/KahlerRicciFlow/NegativeMass.lean#L158)
- [`KAWA.negative_class_limit_mass`](../../LeanGeometry/KahlerRicciFlow/NegativeMass.lean#L322)
- [`KAWA.negative_rescaled_tensor_cluster`](../../LeanGeometry/KahlerRicciFlow/TensorLimit.lean#L269)
- [`KAWA.negative_rescaled_convergence_of_subsequences`](../../LeanGeometry/KahlerRicciFlow/TensorLimit.lean#L297)
- [`KAWA.negative_rescaled_weak_trace_limit`](../../LeanGeometry/KahlerRicciFlow/TensorLimit.lean#L343)
- [`KAWA.smooth_limit_of_local_bounds`](../../LeanGeometry/Geometry/Complex/FormJetCompactness.lean#L93)
- [`KAWA.closedForms_limit_of_local_bounds`](../../LeanGeometry/Geometry/Complex/FormJetCompactness.lean#L208)
- [`KAWA.closedForms_smooth_subsequence`](../../LeanGeometry/Geometry/Complex/ClosedFormCompactness.lean#L122)
- [`KAWA.negative_normalized_smooth_limit_of_bounds`](../../LeanGeometry/KahlerRicciFlow/FlowCompactness.lean#L31)
- [`KAWA.negative_rescaled_convergence_iff_bounds`](../../LeanGeometry/KahlerRicciFlow/FlowCompactness.lean#L68)
- [`KAWA.negative_rescaled_convergence_iff_rescaled_bounds`](../../LeanGeometry/KahlerRicciFlow/FlowCompactness.lean#L88)
- [`KAWA.timeSlab`](../../LeanGeometry/KahlerRicciFlow/TimeSlab.lean#L31)
- [`KAWA.IsKahlerRicciFlowOn.timeSlab_isFlow`](../../LeanGeometry/KahlerRicciFlow/TimeSlab.lean#L35)
- [`KAWA.negative_timeSlab_comparison`](../../LeanGeometry/KahlerRicciFlow/TimeSlab.lean#L88)
- [`KAWA.negative_normalized_chart_zero_bound`](../../LeanGeometry/KahlerRicciFlow/TimeSlab.lean#L114)
- [`KAWA.negative_normalized_jet_bounds_of_midpoint`](../../LeanGeometry/KahlerRicciFlow/TimeSlab.lean#L171)
- [`KAWA.negative_smooth_convergence_of_interior_estimate`](../../LeanGeometry/KahlerRicciFlow/Midpoint.lean#L19)

## 5.3 · Theorem · [p. 38](https://arxiv.org/pdf/1508.04823v5#page=38)

Partial

- [`KAWA.normalized_flow_background`](../../LeanGeometry/KahlerRicciFlow/NormalizedFlow.lean#L97)
- [`KAWA.normalized_iff_potential`](../../LeanGeometry/KahlerRicciFlow/NormalizedPotential.lean#L63)
- [`KAWA.rescaled_limit_iff`](../../LeanGeometry/KahlerRicciFlow/RescaledLimit.lean#L90)
- [`KAWA.normalized_metric_on_compact`](../../LeanGeometry/KahlerRicciFlow/NormalizedMetric.lean#L155)
- [`KAWA.normalized_limit_on_regular`](../../LeanGeometry/KahlerRicciFlow/NormalizedLimit.lean#L28)
- [`KAWA.normalized_limit_independent`](../../LeanGeometry/KahlerRicciFlow/NormalizedIndependence.lean#L28)
- [`KAWA.normalized_limit_form_eq`](../../LeanGeometry/KahlerRicciFlow/NormalizedRegular.lean#L43)

## U5.keUnique · Step · [p. 38](https://arxiv.org/pdf/1508.04823v5#page=38)

Original claim proved

- [`KAWA.negative_einstein_unique`](../../LeanGeometry/Geometry/Kahler/NegativeEinstein.lean#L50)

## U5.normalized · Definition · [p. 38](https://arxiv.org/pdf/1508.04823v5#page=38)

Definition implemented

- [`KAWA.IsNormalizedFlow`](../../LeanGeometry/KahlerRicciFlow/Normalization.lean#L28)
- [`KAWA.isNormalizedFlow_iff`](../../LeanGeometry/KahlerRicciFlow/Normalization.lean#L35)

## U5.rescale · Step · [p. 38](https://arxiv.org/pdf/1508.04823v5#page=38)

Original claim proved

- [`KAWA.normalizeFlow`](../../LeanGeometry/KahlerRicciFlow/Normalization.lean#L43)
- [`KAWA.denormalizeFlow`](../../LeanGeometry/KahlerRicciFlow/Normalization.lean#L46)
- [`KAWA.ricciForm_smul`](../../LeanGeometry/Geometry/Kahler/RicciScale.lean#L30)
- [`KAWA.normalized_flow_iff`](../../LeanGeometry/KahlerRicciFlow/NormalizedFlow.lean#L73)
- [`KAWA.denormalized_flow_iff`](../../LeanGeometry/KahlerRicciFlow/NormalizedFlow.lean#L78)
- [`KAWA.SmoothLimitOn`](../../LeanGeometry/KahlerRicciFlow/RescaledLimit.lean#L28)
- [`KAWA.rescaled_limit_iff`](../../LeanGeometry/KahlerRicciFlow/RescaledLimit.lean#L90)

## U5.class · Step · [p. 38–39](https://arxiv.org/pdf/1508.04823v5#page=38)

Original claim proved

- [`KAWA.normalized_flow_class`](../../LeanGeometry/KahlerRicciFlow/NormalizedFlow.lean#L83)
- [`KAWA.normalized_flow_background`](../../LeanGeometry/KahlerRicciFlow/NormalizedFlow.lean#L97)

## U5.ma · Step · [p. 39](https://arxiv.org/pdf/1508.04823v5#page=39)

Original claim proved

- [`KAWA.long_flow_potential`](../../LeanGeometry/KahlerRicciFlow/LongPotential.lean#L26)
- [`KAWA.kahlerLog_smul`](../../LeanGeometry/KahlerRicciFlow/LongPotential.lean#L63)
- [`KAWA.normalized_iff_potential`](../../LeanGeometry/KahlerRicciFlow/NormalizedPotential.lean#L63)
- [`KAWA.normalized_potential_unique`](../../LeanGeometry/KahlerRicciFlow/NormalizedOrder.lean#L140)

## U5.barrier · Step · [p. 39](https://arxiv.org/pdf/1508.04823v5#page=39)

Partial

- [`KAWA.negative_class_barrier`](../../LeanGeometry/KahlerRicciFlow/NegativeBarrier.lean#L25)

## U5.phiUpper · Step · [p. 39](https://arxiv.org/pdf/1508.04823v5#page=39)

Original claim proved

- [`KAWA.SmoothScalarFamily.continuousOn`](../../LeanGeometry/KahlerRicciFlow/NormalizedUpper.lean#L20)
- [`KAWA.normalized_potential_upper`](../../LeanGeometry/KahlerRicciFlow/NormalizedUpper.lean#L95)

## U5.dotUpper · Step · [p. 39–40](https://arxiv.org/pdf/1508.04823v5#page=39)

Original claim proved

- [`KAWA.normalized_comparison`](../../LeanGeometry/KahlerRicciFlow/UniformComparison.lean#L155)
- [`KAWA.normalized_speed_upper`](../../LeanGeometry/KahlerRicciFlow/NormalizedSpeed.lean#L51)

## U5.logLower · Step · [p. 40](https://arxiv.org/pdf/1508.04823v5#page=40)

Original claim proved

- [`KAWA.exists_singular_max_on`](../../LeanGeometry/KahlerRicciFlow/NormalizedLower.lean#L33)
- [`KAWA.normalized_weight_log_lower`](../../LeanGeometry/KahlerRicciFlow/NormalizedLower.lean#L170)
- [`KAWA.normalized_log_lower`](../../LeanGeometry/KahlerRicciFlow/NormalizedLower.lean#L195)
- [`KAWA.normalized_sum_lower`](../../LeanGeometry/KahlerRicciFlow/NormalizedLower.lean#L223)

## U5.weightedTrace · Step · [p. 40](https://arxiv.org/pdf/1508.04823v5#page=40)

Original claim proved

- [`KAWA.normalized_max_reverse`](../../LeanGeometry/KahlerRicciFlow/NormalizedMaximum.lean#L25)
- [`KAWA.metricTrace_smul_metric`](../../LeanGeometry/KahlerRicciFlow/NormalizedReverse.lean#L24)
- [`KAWA.normalized_reverse_trace`](../../LeanGeometry/KahlerRicciFlow/NormalizedReverse.lean#L41)
- [`KAWA.normalized_log_upper`](../../LeanGeometry/KahlerRicciFlow/NormalizedReverse.lean#L77)
- [`KAWA.normalized_weight_trace`](../../LeanGeometry/KahlerRicciFlow/NormalizedTrace.lean#L40)
- [`KAWA.normalized_trace`](../../LeanGeometry/KahlerRicciFlow/NormalizedTrace.lean#L124)
- [`KAWA.normalized_trace_extended`](../../LeanGeometry/KahlerRicciFlow/NormalizedRegular.lean#L20)

## U5.traceDet · Step · [p. 41](https://arxiv.org/pdf/1508.04823v5#page=41)

Original claim proved

- [`KAWA.relative_trace_det`](../../LeanGeometry/Analysis/Matrix/TraceDet.lean#L141)
- [`KAWA.metricTrace_le_density_ratio`](../../LeanGeometry/Geometry/Kahler/MetricTraceDet.lean#L25)
- [`KAWA.metricTrace_le_exp_log_ratio`](../../LeanGeometry/Geometry/Kahler/MetricTraceDet.lean#L41)

## U5.traceScalar · Step · [p. 41](https://arxiv.org/pdf/1508.04823v5#page=41)

Counterexample and correction proved

- [`KAWA.trace_scalar_printed_counterexample`](../../LeanGeometry/Analysis/Matrix/TraceDet.lean#L87)
- [`KAWA.trace_scalar_corrected`](../../LeanGeometry/Analysis/Matrix/TraceDet.lean#L94)

## U5.localEstimates · Step · [p. 41](https://arxiv.org/pdf/1508.04823v5#page=41)

Partial

- [`KAWA.normalized_volume_lower`](../../LeanGeometry/KahlerRicciFlow/NormalizedMetric.lean#L27)
- [`KAWA.normalized_weight_metric_on_compact`](../../LeanGeometry/KahlerRicciFlow/NormalizedMetric.lean#L135)
- [`KAWA.normalized_metric_on_compact`](../../LeanGeometry/KahlerRicciFlow/NormalizedMetric.lean#L155)

## U5.localKE · Step · [p. 42](https://arxiv.org/pdf/1508.04823v5#page=42)

Partial

- [`KAWA.normalized_potential_antitone`](../../LeanGeometry/Analysis/ExponentialCorrection.lean#L49)
- [`KAWA.normalized_potential_tendsto`](../../LeanGeometry/Analysis/ExponentialCorrection.lean#L64)
- [`KAWA.normalized_potential_limit`](../../LeanGeometry/Analysis/ExponentialCorrection.lean#L93)
- [`KAWA.normalized_speed_zero_sequence`](../../LeanGeometry/Analysis/ExponentialCorrection.lean#L121)
- [`KAWA.normalized_limit_on_regular`](../../LeanGeometry/KahlerRicciFlow/NormalizedLimit.lean#L28)

## U5.limitMass · Step · [p. 42](https://arxiv.org/pdf/1508.04823v5#page=42)

Partial

- [`KAWA.normalized_topPowerIntegral_tendsto`](../../LeanGeometry/KahlerRicciFlow/NegativeMass.lean#L260)
- [`KAWA.normalized_exponential_mass`](../../LeanGeometry/KahlerRicciFlow/GeneralMass.lean#L223)
- [`KAWA.positiveVolumeMeasure_poles_null`](../../LeanGeometry/Geometry/Kahler/PositiveVolumeMeasure.lean#L38)
- [`KAWA.normalized_limit_mass_with_barrier`](../../LeanGeometry/KahlerRicciFlow/GeneralMass.lean#L269)

## U5.independence · Step · [p. 42](https://arxiv.org/pdf/1508.04823v5#page=42)

Original claim proved

- [`KAWA.normalized_potential_mono`](../../LeanGeometry/KahlerRicciFlow/NormalizedOrder.lean#L56)
- [`KAWA.normalized_potential_sum`](../../LeanGeometry/KahlerRicciFlow/NormalizedOrder.lean#L98)
- [`KAWA.normalized_mix_at_max`](../../LeanGeometry/KahlerRicciFlow/NormalizedMix.lean#L122)
- [`KAWA.asymptotic_comparison`](../../LeanGeometry/KahlerRicciFlow/AsymptoticComparison.lean#L17)
- [`KAWA.normalized_limit_le`](../../LeanGeometry/KahlerRicciFlow/NormalizedComparison.lean#L24)
- [`KAWA.normalized_limit_independent`](../../LeanGeometry/KahlerRicciFlow/NormalizedIndependence.lean#L28)
- [`KAWA.normalized_limit_form_eq`](../../LeanGeometry/KahlerRicciFlow/NormalizedRegular.lean#L43)

## U5.abundance · Conjecture · [p. 43](https://arxiv.org/pdf/1508.04823v5#page=43)

Incomplete

## U5.semiample · Definition · [p. 43](https://arxiv.org/pdf/1508.04823v5#page=43)

Incomplete

## U5.morphism · Step · [p. 43](https://arxiv.org/pdf/1508.04823v5#page=43)

Incomplete

## U5.fibration · Step · [p. 44](https://arxiv.org/pdf/1508.04823v5#page=44)

Incomplete

## 5.4 · Lemma · [p. 44](https://arxiv.org/pdf/1508.04823v5#page=44)

Incomplete

## U5.noSemiample · Step · [p. 44](https://arxiv.org/pdf/1508.04823v5#page=44)

Incomplete

## U5.parallel · Step · [p. 44–45](https://arxiv.org/pdf/1508.04823v5#page=44)

Incomplete

## U5.zeroCase · Step · [p. 45](https://arxiv.org/pdf/1508.04823v5#page=45)

Incomplete

## U5.maxCase · Step · [p. 45](https://arxiv.org/pdf/1508.04823v5#page=45)

Incomplete

## U5.singular · Definition · [p. 45](https://arxiv.org/pdf/1508.04823v5#page=45)

Partial

- [`KAWA.holomorphic_submersion_isOpenMap`](../../LeanGeometry/Geometry/Complex/HolomorphicSubmersion.lean#L213)
- [`KAWA.submersion_fiber_atlas`](../../LeanGeometry/Geometry/Complex/FiberAtlas.lean#L140)

## U5.cyFibers · Step · [p. 45–46](https://arxiv.org/pdf/1508.04823v5#page=45)

Incomplete

## 5.5 · Theorem · [p. 46](https://arxiv.org/pdf/1508.04823v5#page=46)

Incomplete

## U5.currents · Step · [p. 46](https://arxiv.org/pdf/1508.04823v5#page=46)

Incomplete

## U5.scalarBound · Step · [p. 46](https://arxiv.org/pdf/1508.04823v5#page=46)

Incomplete

## U5.completedBase · Conjecture · [p. 46–47](https://arxiv.org/pdf/1508.04823v5#page=46)

Incomplete

## U5.singularCase · Step · [p. 47](https://arxiv.org/pdf/1508.04823v5#page=47)

Incomplete

## U5.smoothCase · Definition · [p. 47](https://arxiv.org/pdf/1508.04823v5#page=47)

Incomplete

## U5.bundle · Step · [p. 47](https://arxiv.org/pdf/1508.04823v5#page=47)

Incomplete

## 5.6 · Lemma · [p. 47](https://arxiv.org/pdf/1508.04823v5#page=47)

Original claim proved

- [`KAWA.holomorphic_submersion_coordinates`](../../LeanGeometry/Geometry/Complex/HolomorphicSubmersion.lean#L203)
- [`KAWA.submersion_fiber_charts`](../../LeanGeometry/Geometry/Complex/HolomorphicSubmersion.lean#L245)
- [`KAWA.submersion_fiber_atlas`](../../LeanGeometry/Geometry/Complex/FiberAtlas.lean#L140)
- [`KAWA.fiber_transition_det`](../../LeanGeometry/Geometry/Complex/FiberJacobian.lean#L59)
- [`KAWA.canonicalCoeff_change`](../../LeanGeometry/Geometry/Complex/CanonicalLine.lean#L108)
- [`KAWA.fiber_adjunction`](../../LeanGeometry/Geometry/Complex/FiberAdjunction.lean#L193)
- [`KAWA.fiber_adjunction_all`](../../LeanGeometry/Geometry/Complex/FiberAdjunction.lean#L165)

## U5.wp · Definition · [p. 48](https://arxiv.org/pdf/1508.04823v5#page=48)

Incomplete

## U5.wpGlobal · Step · [p. 48](https://arxiv.org/pdf/1508.04823v5#page=48)

Incomplete

## 5.7 · Proposition · [p. 49](https://arxiv.org/pdf/1508.04823v5#page=49)

Incomplete

## U5.cyclicCover · Step · [p. 49](https://arxiv.org/pdf/1508.04823v5#page=49)

Incomplete

## U5.ks · Step · [p. 49](https://arxiv.org/pdf/1508.04823v5#page=49)

Incomplete

## U5.wpBundle · Step · [p. 49](https://arxiv.org/pdf/1508.04823v5#page=49)

Incomplete

## 5.8 · Proposition · [p. 50](https://arxiv.org/pdf/1508.04823v5#page=50)

Incomplete

## U5.directImage · Step · [p. 50](https://arxiv.org/pdf/1508.04823v5#page=50)

Incomplete

## U5.canonicalFormula · Step · [p. 50](https://arxiv.org/pdf/1508.04823v5#page=50)

Incomplete

## U5.translate · Step · [p. 51](https://arxiv.org/pdf/1508.04823v5#page=51)

Incomplete

## U5.srfPotential · Step · [p. 51](https://arxiv.org/pdf/1508.04823v5#page=51)

Incomplete

## U5.srf · Definition · [p. 51](https://arxiv.org/pdf/1508.04823v5#page=51)

Incomplete

## U5.fiberProduct · Step · [p. 51](https://arxiv.org/pdf/1508.04823v5#page=51)

Incomplete

## U5.srfQuestion · Problem · [p. 51](https://arxiv.org/pdf/1508.04823v5#page=51)

Incomplete

## 5.9 · Proposition · [p. 52](https://arxiv.org/pdf/1508.04823v5#page=52)

Incomplete

## U5.fiberRatio · Step · [p. 52](https://arxiv.org/pdf/1508.04823v5#page=52)

Incomplete

## U5.fiberVolume · Step · [p. 52](https://arxiv.org/pdf/1508.04823v5#page=52)

Incomplete

## 5.10 · Proposition · [p. 53](https://arxiv.org/pdf/1508.04823v5#page=53)

Incomplete

## U5.baseDensity · Step · [p. 53](https://arxiv.org/pdf/1508.04823v5#page=53)

Incomplete

## U5.basePotential · Step · [p. 53](https://arxiv.org/pdf/1508.04823v5#page=53)

Incomplete

## U5.reference · Definition · [p. 54](https://arxiv.org/pdf/1508.04823v5#page=54)

Incomplete

## U5.refLower · Step · [p. 54](https://arxiv.org/pdf/1508.04823v5#page=54)

Incomplete

## U5.collapseMA · Step · [p. 54](https://arxiv.org/pdf/1508.04823v5#page=54)

Incomplete

## 5.11 · Lemma · [p. 55](https://arxiv.org/pdf/1508.04823v5#page=55)

Incomplete

## U5.referenceVolume · Step · [p. 55](https://arxiv.org/pdf/1508.04823v5#page=55)

Incomplete

## U5.decayPhi · Step · [p. 56](https://arxiv.org/pdf/1508.04823v5#page=56)

Incomplete

## U5.dotBound · Step · [p. 56](https://arxiv.org/pdf/1508.04823v5#page=56)

Incomplete

## U5.oneSidedDerivative · Step · [p. 56–57](https://arxiv.org/pdf/1508.04823v5#page=56)

Incomplete

## U5.interpolate · Step · [p. 57](https://arxiv.org/pdf/1508.04823v5#page=57)

Incomplete

## 5.12 · Lemma · [p. 57](https://arxiv.org/pdf/1508.04823v5#page=57)

Incomplete

## U5.schwarz · Step · [p. 58](https://arxiv.org/pdf/1508.04823v5#page=58)

Incomplete

## U5.average · Definition · [p. 59](https://arxiv.org/pdf/1508.04823v5#page=59)

Incomplete

## 5.13 · Lemma · [p. 59](https://arxiv.org/pdf/1508.04823v5#page=59)

Partial

- [`KAWA.printed_wedge_exponent_counterexample`](../../LeanGeometry/Analysis/SymmetricMean/WedgeEstimate.lean#L81)
- [`KAWA.normalizedESymm_le_pow_of_support_card_le`](../../LeanGeometry/Analysis/SymmetricMean/WedgeSpectrum.lean#L38)

## U5.wedgeEstimate · Step · [p. 59](https://arxiv.org/pdf/1508.04823v5#page=59)

Partial

- [`KAWA.normalizedESymm_printed_exponent_counterexample`](../../LeanGeometry/Analysis/SymmetricMean/WedgeSpectrum.lean#L57)
- [`KAWA.normalizedESymm_le_pow`](../../LeanGeometry/Analysis/SymmetricMean/Maclaurin.lean#L237)

## 5.14 · Lemma · [p. 60](https://arxiv.org/pdf/1508.04823v5#page=60)

Incomplete

## U5.pushforward · Step · [p. 60](https://arxiv.org/pdf/1508.04823v5#page=60)

Incomplete

## 5.15 · Proposition · [p. 60](https://arxiv.org/pdf/1508.04823v5#page=60)

Incomplete

## 5.16 · Lemma · [p. 61](https://arxiv.org/pdf/1508.04823v5#page=61)

Incomplete

## 5.17 · Theorem · [p. 62](https://arxiv.org/pdf/1508.04823v5#page=62)

Partial

- [`KAWA.vertical_trace_schur`](../../LeanGeometry/Analysis/Matrix/VerticalBlock.lean#L58)
- [`KAWA.scaled_vertical_trace_counterexample`](../../LeanGeometry/Analysis/Matrix/VerticalFamily.lean#L125)

## U5.baseConvergence · Step · [p. 62](https://arxiv.org/pdf/1508.04823v5#page=62)

Partial

- [`KAWA.exponential_matrix_convergence`](../../LeanGeometry/Analysis/Matrix/SpectralBounds.lean#L43)

## 5.18 · Lemma · [p. 63](https://arxiv.org/pdf/1508.04823v5#page=63)

Original claim proved

- [`KAWA.hilbertSchmidt_estimate`](../../LeanGeometry/Analysis/Matrix/HilbertSchmidtEstimate.lean#L15)
- [`KAWA.frobenius_sub_one_sq_le`](../../LeanGeometry/Analysis/Matrix/HilbertSchmidt.lean#L51)
- [`KAWA.frobenius_sub_one_sq_le_of_maclaurin`](../../LeanGeometry/Analysis/SymmetricMean/MaclaurinBounds.lean#L94)

## U5.symm · Definition · [p. 63](https://arxiv.org/pdf/1508.04823v5#page=63)

Definition implemented

- [`KAWA.normalizedESymm`](../../LeanGeometry/Analysis/SymmetricMean/Elementary.lean#L24)

## U5.maclaurin · Step · [p. 63](https://arxiv.org/pdf/1508.04823v5#page=63)

Original claim proved

- [`KAWA.maclaurin_estimate`](../../LeanGeometry/Analysis/Matrix/MaclaurinMatrix.lean#L36)
- [`KAWA.normalizedESymm_root_antitone`](../../LeanGeometry/Analysis/SymmetricMean/Maclaurin.lean#L227)

## U5.spectral · Step · [p. 63](https://arxiv.org/pdf/1508.04823v5#page=63)

Original claim proved

- [`KAWA.frobenius_sub_one_sq_eq`](../../LeanGeometry/Analysis/Matrix/HilbertSchmidt.lean#L30)
- [`KAWA.sum_sq_sub_one_eq_normalizedESymm`](../../LeanGeometry/Analysis/SymmetricMean/Elementary.lean#L74)
- [`KAWA.frobenius_sub_one_sq_eq_normalizedESymm`](../../LeanGeometry/Analysis/SymmetricMean/Elementary.lean#L95)

## 5.19 · Theorem · [p. 63](https://arxiv.org/pdf/1508.04823v5#page=63)

Incomplete

## U5.localCalabi · Step · [p. 64](https://arxiv.org/pdf/1508.04823v5#page=64)

Incomplete

## U5.calabiEvolution · Step · [p. 64](https://arxiv.org/pdf/1508.04823v5#page=64)

Incomplete

## 5.20 · Theorem · [p. 66](https://arxiv.org/pdf/1508.04823v5#page=66)

Incomplete

## U5.dilateBase · Step · [p. 66](https://arxiv.org/pdf/1508.04823v5#page=66)

Incomplete

## 5.21 · Lemma · [p. 67–68](https://arxiv.org/pdf/1508.04823v5#page=67)

Partial

- [`KAWA.abs_le_of_zero_mean`](../../LeanGeometry/Geometry/Metric/ZeroMean.lean#L50)
- [`KAWA.eventually_abs_le_of_zero_mean`](../../LeanGeometry/Geometry/Metric/ZeroMean.lean#L91)

## U5.ballLower · Step · [p. 68](https://arxiv.org/pdf/1508.04823v5#page=68)

Incomplete

## 5.22 · Theorem · [p. 68](https://arxiv.org/pdf/1508.04823v5#page=68)

Partial

- [`KAWA.exponential_matrix_convergence`](../../LeanGeometry/Analysis/Matrix/SpectralBounds.lean#L43)

## U5.fiberDet · Step · [p. 69](https://arxiv.org/pdf/1508.04823v5#page=69)

Incomplete

## U5.fiberTrace · Step · [p. 70](https://arxiv.org/pdf/1508.04823v5#page=70)

Incomplete

## U5.verticalTrace · Step · [p. 71](https://arxiv.org/pdf/1508.04823v5#page=71)

Partial

- [`KAWA.vertical_trace_comparison`](../../LeanGeometry/Analysis/Matrix/VerticalBlock.lean#L91)
- [`KAWA.mixed_block_family`](../../LeanGeometry/Analysis/Matrix/VerticalFamily.lean#L103)
- [`KAWA.scaled_vertical_trace_counterexample`](../../LeanGeometry/Analysis/Matrix/VerticalFamily.lean#L125)

## U5.ghApplication · Step · [p. 71](https://arxiv.org/pdf/1508.04823v5#page=71)

Partial

- [`KAWA.ghConverges_of_path_comparison`](../../LeanGeometry/Geometry/Metric/LengthComparison.lean#L26)

## 5.23 · Theorem · [p. 72](https://arxiv.org/pdf/1508.04823v5#page=72)

Partial

- [`KAWA.Flat.flat_quotient_counterexample`](../../LeanGeometry/Geometry/Metric/LengthComparison.lean#L88)
- [`KAWA.Flat.local_squared_distance`](../../LeanGeometry/Geometry/Metric/FlatGeometry.lean#L68)
- [`KAWA.Flat.minimizing_segment`](../../LeanGeometry/Geometry/Metric/FlatGeometry.lean#L95)
- [`KAWA.ghConverges_of_path_comparison`](../../LeanGeometry/Geometry/Metric/LengthComparison.lean#L26)

## U5.ghSection · Step · [p. 72](https://arxiv.org/pdf/1508.04823v5#page=72)

Incomplete

## U5.ghUpper · Step · [p. 72](https://arxiv.org/pdf/1508.04823v5#page=72)

Incomplete

## U5.ghLower · Step · [p. 72](https://arxiv.org/pdf/1508.04823v5#page=72)

Partial

- [`KAWA.Flat.projected_distance_failure`](../../LeanGeometry/Geometry/Metric/LengthComparison.lean#L73)

## 5.24 · Theorem · [p. 73](https://arxiv.org/pdf/1508.04823v5#page=73)

Incomplete

## U5.smoothCollapse · Conjecture · [p. 73](https://arxiv.org/pdf/1508.04823v5#page=73)

Incomplete

## U5.nonflat · Step · [p. 73](https://arxiv.org/pdf/1508.04823v5#page=73)

Incomplete

## U5.torusEst · Step · [p. 74](https://arxiv.org/pdf/1508.04823v5#page=74)

Incomplete

## U5.torusCover · Step · [p. 74](https://arxiv.org/pdf/1508.04823v5#page=74)

Incomplete

## 5.25 · Proposition · [p. 74](https://arxiv.org/pdf/1508.04823v5#page=74)

Incomplete

## U5.period · Step · [p. 75](https://arxiv.org/pdf/1508.04823v5#page=75)

Incomplete

## U5.localComparison · Step · [p. 75](https://arxiv.org/pdf/1508.04823v5#page=75)

Incomplete

## U5.stretch · Step · [p. 75](https://arxiv.org/pdf/1508.04823v5#page=75)

Incomplete

## U5.quotientEst · Step · [p. 76](https://arxiv.org/pdf/1508.04823v5#page=76)

Incomplete

## 6.1 · Conjecture · [p. 77](https://arxiv.org/pdf/1508.04823v5#page=77)

Incomplete

## U6.finiteCases · Step · [p. 77](https://arxiv.org/pdf/1508.04823v5#page=77)

Incomplete

## 6.2 · Conjecture · [p. 77](https://arxiv.org/pdf/1508.04823v5#page=77)

Incomplete

## U6.infiniteCases · Step · [p. 78](https://arxiv.org/pdf/1508.04823v5#page=78)

Incomplete

## U6.abundanceIff · Step · [p. 78](https://arxiv.org/pdf/1508.04823v5#page=78)

Partial

- [`KAWA.nefNumericalDimension`](../../LeanGeometry/Geometry/Kahler/NumericalDimension.lean#L27)
- [`KAWA.nefNumericalDimension_eq`](../../LeanGeometry/Geometry/Kahler/NumericalDimension.lean#L31)
- [`KAWA.topPowerIntegral_uniform_nef_ray_le`](../../LeanGeometry/Geometry/Kahler/VolumeMonotonicity.lean#L68)
- [`KAWA.topPowerIntegral_nef_ray_le`](../../LeanGeometry/Geometry/Kahler/VolumeMonotonicity.lean#L92)
- [`KAWA.nefNumericalDimension_independent`](../../LeanGeometry/Geometry/Kahler/NumericalDimension.lean#L101)
- [`KAWA.nefNumericalDimension_zero_iff`](../../LeanGeometry/Geometry/Kahler/NumericalDimension.lean#L107)
- [`KAWA.nefNumericalDimension_full_iff`](../../LeanGeometry/Geometry/Kahler/NumericalDimension.lean#L123)
- [`KAWA.IsKahlerRicciFlowOn.volume_growth_iff_numericalDimension`](../../LeanGeometry/KahlerRicciFlow/NumericalGrowth.lean#L22)

## 6.3 · Conjecture · [p. 78](https://arxiv.org/pdf/1508.04823v5#page=78)

Partial

- [`KAWA.VolumeGrowth.not_upper_bound_at_zero`](../../LeanGeometry/Analysis/Polynomial/VolumeGrowth.lean#L79)
- [`KAWA.VolumeGrowth.two_sided_growth`](../../LeanGeometry/Analysis/Polynomial/VolumeGrowth.lean#L129)
- [`KAWA.VolumeGrowth.ratio_tendsto_leading`](../../LeanGeometry/Analysis/Polynomial/PositivePolynomial.lean#L18)
- [`KAWA.VolumeGrowth.positive_polynomial_bounds`](../../LeanGeometry/Analysis/Polynomial/PositivePolynomial.lean#L28)
- [`KAWA.IsKahlerRicciFlowOn.no_positive_power_from_zero`](../../LeanGeometry/KahlerRicciFlow/CanonicalGrowth.lean#L49)
- [`KAWA.IsKahlerRicciFlowOn.topPower_growth`](../../LeanGeometry/KahlerRicciFlow/IntersectionGrowth.lean#L45)
- [`KAWA.IsKahlerRicciFlowOn.canonical_growth`](../../LeanGeometry/KahlerRicciFlow/CanonicalGrowth.lean#L57)
- [`KAWA.IsKahlerRicciFlowOn.volume_growth_iff_numericalDimension`](../../LeanGeometry/KahlerRicciFlow/NumericalGrowth.lean#L22)
- [`KAWA.IsKahlerRicciFlowOn.large_time_growth_iff_numericalDimension`](../../LeanGeometry/KahlerRicciFlow/NumericalGrowth.lean#L36)
- [`KAWA.IsKahlerRicciFlowOn.same_volume_exponents`](../../LeanGeometry/KahlerRicciFlow/NumericalGrowth.lean#L73)

## U6.abundantGrowth · Step · [p. 78](https://arxiv.org/pdf/1508.04823v5#page=78)

Partial

- [`KAWA.VolumeGrowth.remainder_le`](../../LeanGeometry/Analysis/Polynomial/VolumeGrowth.lean#L112)
- [`KAWA.VolumeGrowth.two_sided_growth`](../../LeanGeometry/Analysis/Polynomial/VolumeGrowth.lean#L129)
- [`KAWA.IsKahlerRicciFlowOn.canonical_growth`](../../LeanGeometry/KahlerRicciFlow/CanonicalGrowth.lean#L57)
- [`KAWA.nef_ray_growth`](../../LeanGeometry/Geometry/Kahler/NumericalDimension.lean#L59)

## 6.4 · Proposition · [p. 78–79](https://arxiv.org/pdf/1508.04823v5#page=78)

Original claim proved

- [`KAWA.VolumeGrowth.eq_C_of_bounded`](../../LeanGeometry/Analysis/Polynomial/VolumeGrowth.lean#L20)
- [`KAWA.VolumeGrowth.bounded_iff`](../../LeanGeometry/Analysis/Polynomial/VolumeGrowth.lean#L63)
- [`KAWA.IsKahlerRicciFlowOn.volume_polynomial`](../../LeanGeometry/KahlerRicciFlow/FlowVolume.lean#L52)
- [`KAWA.IsKahlerRicciFlowOn.bounded_topPower_iff_bounded_volume`](../../LeanGeometry/Bridges/Kahler/VolumeNormalization.lean#L19)
- [`KAWA.IsKahlerRicciFlowOn.volume_constant_of_firstChern_zero`](../../LeanGeometry/KahlerRicciFlow/FlowVolume.lean#L65)
- [`KAWA.zero_of_bounded_kahler_ray_constant_trace`](../../LeanGeometry/Geometry/Kahler/VolumeRigidity.lean#L112)
- [`KAWA.exists_componentwise_constant_trace`](../../LeanGeometry/Geometry/Kahler/ComponentTrace.lean#L196)
- [`KAWA.class_zero_of_bounded_kahler_ray`](../../LeanGeometry/Geometry/Kahler/BoundedRay.lean#L16)
- [`KAWA.IsKahlerRicciFlowOn.bounded_volume_iff_firstChern_zero`](../../LeanGeometry/KahlerRicciFlow/CalabiYau.lean#L26)
- [`KAWA.IsKahlerRicciFlowOn.bounded_volume_iff_deRham_firstChern_zero`](../../LeanGeometry/KahlerRicciFlow/CalabiYau.lean#L48)
- [`KAWA.IsKahlerRicciFlowOn.bounded_topPower_iff_deRham_firstChern_zero`](../../LeanGeometry/KahlerRicciFlow/CalabiYau.lean#L57)

## U6.volume · Step · [p. 79](https://arxiv.org/pdf/1508.04823v5#page=79)

Original claim proved

- [`KAWA.relativeDet_polynomial`](../../LeanGeometry/Geometry/Kahler/RelativeDet.lean#L84)
- [`KAWA.integral_polynomial_family`](../../LeanGeometry/Analysis/Polynomial/PolynomialIntegral.lean#L26)
- [`KAWA.topPowerIntegral_polynomial`](../../LeanGeometry/Geometry/Kahler/TopPower.lean#L71)
- [`KAWA.IsKahlerRicciFlowOn.volume_formula`](../../LeanGeometry/KahlerRicciFlow/FlowVolume.lean#L41)
- [`KAWA.IsKahlerRicciFlowOn.volume_polynomial`](../../LeanGeometry/KahlerRicciFlow/FlowVolume.lean#L52)
- [`KAWA.IsKahlerRicciFlowOn.volume_constant_of_firstChern_zero`](../../LeanGeometry/KahlerRicciFlow/FlowVolume.lean#L65)
- [`KAWA.coeff_topPower_polynomial`](../../LeanGeometry/Geometry/Kahler/MixedPolynomial.lean#L23)
- [`KAWA.mixedPowerIntegral_eq_of_class_eq`](../../LeanGeometry/Geometry/Kahler/MixedPolynomial.lean#L53)
- [`KAWA.mixedPowerIntegral_univ`](../../LeanGeometry/Geometry/Kahler/NumericalDimension.lean#L45)
- [`KAWA.topPowerIntegral_le_add`](../../LeanGeometry/Geometry/Kahler/VolumeMonotonicity.lean#L34)
- [`KAWA.topPowerIntegral_smul`](../../LeanGeometry/Geometry/Kahler/VolumeMonotonicity.lean#L59)

## U6.firstMixed · Step · [p. 79](https://arxiv.org/pdf/1508.04823v5#page=79)

Original claim proved

- [`KAWA.VolumeGrowth.first_mixed_eq_zero`](../../LeanGeometry/Analysis/Polynomial/VolumeGrowth.lean#L51)
- [`KAWA.IsKahlerRicciFlowOn.integral_slope_zero_of_bounded_volume`](../../LeanGeometry/KahlerRicciFlow/FlowVolume.lean#L91)
- [`KAWA.topPowerIntegral_variation`](../../LeanGeometry/Geometry/Kahler/TopPower.lean#L50)
- [`KAWA.mixedRatio`](../../LeanGeometry/Geometry/Kahler/FirstMixedIntegral.lean#L23)
- [`KAWA.mixedRatio_eq_trace`](../../LeanGeometry/Geometry/Kahler/FirstMixedIntegral.lean#L30)
- [`KAWA.firstMixedIntegral`](../../LeanGeometry/Geometry/Kahler/FirstMixedIntegral.lean#L47)
- [`KAWA.firstMixedIntegral_eq`](../../LeanGeometry/Geometry/Kahler/FirstMixedIntegral.lean#L51)
- [`KAWA.IsKahlerRicciFlowOn.firstMixed_zero_of_bounded_volume`](../../LeanGeometry/KahlerRicciFlow/FirstMixedVanishing.lean#L22)

## U6.primitive · Step · [p. 79](https://arxiv.org/pdf/1508.04823v5#page=79)

Original claim proved

- [`KAWA.integral_trace_nonneg_of_nef`](../../LeanGeometry/Geometry/Kahler/NefTrace.lean#L51)
- [`KAWA.zero_of_primitive_nef`](../../LeanGeometry/Geometry/Kahler/NefTrace.lean#L75)
- [`KAWA.firstMixed_eq_zero_iff_of_nef`](../../LeanGeometry/Geometry/Kahler/NefRigidity.lean#L44)
- [`KAWA.mixedPowerIntegral`](../../LeanGeometry/Geometry/Kahler/Intersections.lean#L107)
- [`KAWA.mixedPowerIntegral_card`](../../LeanGeometry/Geometry/Kahler/Intersections.lean#L112)
- [`KAWA.mixedDetRatio_interpolation`](../../LeanGeometry/Geometry/Kahler/Intersections.lean#L76)
- [`KAWA.mixedPowerIntegral_zero_of_class_zero`](../../LeanGeometry/Geometry/Kahler/Intersections.lean#L119)
- [`KAWA.nef_mixed_vanishing`](../../LeanGeometry/Geometry/Kahler/Intersections.lean#L144)
- [`KAWA.IsKahlerRicciFlowOn.canonical_second_mixed_zero`](../../LeanGeometry/KahlerRicciFlow/IntersectionGrowth.lean#L28)

## U6.finiteTypes · Definition · [p. 79](https://arxiv.org/pdf/1508.04823v5#page=79)

Definition implemented

- [`KAWA.IsTypeI`](../../LeanGeometry/KahlerRicciFlow/SingularityTypes.lean#L18)
- [`KAWA.IsTypeIIa`](../../LeanGeometry/KahlerRicciFlow/SingularityTypes.lean#L23)

## 6.5 · Problem · [p. 79](https://arxiv.org/pdf/1508.04823v5#page=79)

Incomplete

## U6.fanoType · Step · [p. 79](https://arxiv.org/pdf/1508.04823v5#page=79)

Incomplete

## U6.fanoScalar · Step · [p. 80](https://arxiv.org/pdf/1508.04823v5#page=80)

Incomplete

## U6.scalarQuestion · Problem · [p. 80](https://arxiv.org/pdf/1508.04823v5#page=80)

Incomplete

## U6.infiniteTypes · Definition · [p. 80](https://arxiv.org/pdf/1508.04823v5#page=80)

Definition implemented

- [`KAWA.IsTypeIII`](../../LeanGeometry/KahlerRicciFlow/SingularityTypes.lean#L28)
- [`KAWA.IsTypeIIb`](../../LeanGeometry/KahlerRicciFlow/SingularityTypes.lean#L33)

## U6.scaling · Step · [p. 80](https://arxiv.org/pdf/1508.04823v5#page=80)

Original claim proved

- [`KAWA.riemannNorm_smul`](../../LeanGeometry/Geometry/Kahler/CurvatureScale.lean#L52)
- [`KAWA.continuousOn_riemannNorm`](../../LeanGeometry/KahlerRicciFlow/CurvatureContinuity.lean#L124)
- [`KAWA.isTypeIII_iff_normalized_bound`](../../LeanGeometry/KahlerRicciFlow/SingularityTypes.lean#L53)
- [`KAWA.isTypeIIb_iff_not_normalized_bound`](../../LeanGeometry/KahlerRicciFlow/SingularityTypes.lean#L87)
- [`KAWA.normalize_isFlow`](../../LeanGeometry/KahlerRicciFlow/NormalizedFlow.lean#L27)

## U6.lowDimension · Step · [p. 80](https://arxiv.org/pdf/1508.04823v5#page=80)

Incomplete

## U6.k3 · Example · [p. 80](https://arxiv.org/pdf/1508.04823v5#page=80)

Incomplete

## 6.6 · Theorem · [p. 80–81](https://arxiv.org/pdf/1508.04823v5#page=80)

Incomplete

## U6.uniruled · Step · [p. 81](https://arxiv.org/pdf/1508.04823v5#page=81)

Incomplete

## 6.7 · Conjecture · [p. 81](https://arxiv.org/pdf/1508.04823v5#page=81)

Incomplete

## U6.surface · Step · [p. 81](https://arxiv.org/pdf/1508.04823v5#page=81)

Incomplete
