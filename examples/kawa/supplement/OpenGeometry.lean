module

public import LeanGeometry.KahlerRicciFlow.CalabiIntrinsic

import all LeanGeometry.Analysis.ChartwisePositivity
import all LeanGeometry.Geometry.Complex.ChartMaximum
import all LeanGeometry.Geometry.Kahler.BackgroundCurvature
import all LeanGeometry.Geometry.Kahler.ChartNorm
import all LeanGeometry.Geometry.Kahler.ChernBianchi
import all LeanGeometry.Geometry.Kahler.ChernCurvature
import all LeanGeometry.Geometry.Kahler.ChernSymmetry
import all LeanGeometry.Geometry.Kahler.ContractedBianchi
import all LeanGeometry.Geometry.Kahler.CurvatureChange
import all LeanGeometry.Geometry.Kahler.FirstChern
import all LeanGeometry.Geometry.Kahler.FormOpen
import all LeanGeometry.Geometry.Kahler.KahlerVolume
import all LeanGeometry.Geometry.Kahler.LoweredCurvature
import all LeanGeometry.Geometry.Kahler.MetricDensity
import all LeanGeometry.Geometry.Kahler.MetricGradient
import all LeanGeometry.Geometry.Kahler.MetricLogDerivative
import all LeanGeometry.Geometry.Kahler.MetricTrace
import all LeanGeometry.Geometry.Kahler.MetricTracePositive
import all LeanGeometry.Geometry.Kahler.PositiveForms
import all LeanGeometry.Geometry.Kahler.RicciContraction
import all LeanGeometry.Geometry.Kahler.TraceContraction
import all LeanGeometry.Geometry.Kahler.TraceDerivatives
import all LeanGeometry.KahlerRicciFlow.CalabiBackground
import all LeanGeometry.KahlerRicciFlow.CalabiBackgroundBound
import all LeanGeometry.KahlerRicciFlow.CalabiCancellation
import all LeanGeometry.KahlerRicciFlow.CalabiConnection
import all LeanGeometry.KahlerRicciFlow.CalabiControl
import all LeanGeometry.KahlerRicciFlow.CalabiCutoff
import all LeanGeometry.KahlerRicciFlow.CalabiDerivative
import all LeanGeometry.KahlerRicciFlow.CalabiIntrinsic
import all LeanGeometry.KahlerRicciFlow.CalabiInvariant
import all LeanGeometry.KahlerRicciFlow.CalabiKato
import all LeanGeometry.KahlerRicciFlow.CalabiLaplacian
import all LeanGeometry.KahlerRicciFlow.CalabiLocal
import all LeanGeometry.KahlerRicciFlow.CalabiMetric
import all LeanGeometry.KahlerRicciFlow.CalabiMixed
import all LeanGeometry.KahlerRicciFlow.CalabiSpace
import all LeanGeometry.KahlerRicciFlow.CalabiTensor
import all LeanGeometry.KahlerRicciFlow.CalabiTime
import all LeanGeometry.KahlerRicciFlow.CalabiUniform
import all LeanGeometry.KahlerRicciFlow.ChartInverseBound
import all LeanGeometry.KahlerRicciFlow.ChernFrame
import all LeanGeometry.KahlerRicciFlow.FlowClass
import all LeanGeometry.KahlerRicciFlow.FlowEquation
import all LeanGeometry.KahlerRicciFlow.FlowEvolution
import all LeanGeometry.KahlerRicciFlow.KatoGradient
import all LeanGeometry.KahlerRicciFlow.LogTraceLaplacian
import all LeanGeometry.KahlerRicciFlow.ShiftJets
import all LeanGeometry.KahlerRicciFlow.TraceBarrier
import all LeanGeometry.KahlerRicciFlow.TraceEvolution
import all LeanGeometry.KahlerRicciFlow.TraceSpatial
import Lean

/-!
# Restriction to open complex manifolds

The local calculations in LeanGeometry have an ambient compactness
parameter. Here we specialize the algebra of their proof terms to the
smaller list of parameters by deleting that unused binder. All generated
statements, definitions and proof terms are typechecked by the Lean kernel.
The procedure skips no proof obligations. A dependence on a genuine use
of compactness prevents the construction.
-/

open Lean Elab Command
set_option Elab.async false
set_option maxHeartbeats 80000000 in
run_cmd do
  let source := (← getEnv).toKernelEnv
  let mut table : NameMap (Name × Nat) := {}
  let group : List String := [
    "KAWA.IsKahler",
    "KAWA.metricMatrix_posDef",
    "KAWA.metricMatrix_det_pos",
    "KAWA.kahlerVolume._proof_2",
    "KAWA.metricMatrix_det_smooth",
    "KAWA.kahlerVolume._proof_3",
    "KAWA.metricMatrix_det_real",
    "KAWA.metricMatrix_det_change",
    "KAWA.kahlerVolume._proof_4",
    "KAWA.kahlerVolume",
    "KAWA.ricciForm",
    "KAWA.IsKahlerRicciFlow",
    "KAWA.IsKahlerRicciFlowOn",
    "KAWA.SmoothMetricFamily.locallySmooth_calabiEnergy",
    "KAWA.calabiEnergy_smooth",
    "_private.LeanGeometry.Geometry.Kahler.CurvatureChange.0.KAWA.metric_times_chern",
    "_private.LeanGeometry.Geometry.Kahler.CurvatureChange.0.KAWA.change_symbol",
    "KAWA.chernSymbol_difference_change",
    "KAWA.calabiEnergy_connection",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiInvariant.0.KAWA.calabiEnergy_gram",
    "KAWA.calabiEnergy_change",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiInvariant.0.KAWA.calabi_preferred_eq",
    "KAWA.calabiFunction._proof_1",
    "KAWA.calabiFunction",
    "KAWA.gradientNormSq",
    "KAWA.metricMatrix_inv_smooth",
    "_private.LeanGeometry.Geometry.Kahler.MetricTrace.0.KAWA.form_trace_smooth",
    "KAWA.form_trace_change",
    "_private.LeanGeometry.Geometry.Kahler.MetricTrace.0.KAWA.preferredTrace_eq",
    "KAWA.realFormTrace._proof_1",
    "KAWA.realFormTrace",
    "KAWA.metricTrace._proof_1",
    "KAWA.metricTrace._proof_2",
    "KAWA.metricTrace",
    "KAWA.complexLaplacian",
    "KAWA.calabiFunction_apply",
    "KAWA.form_trace_real",
    "KAWA.realFormTrace_apply",
    "KAWA.gradientForm_trace",
    "KAWA.trace_gradientForm_eq_normSq",
    "KAWA.gradientNormSq_frame",
    "KAWA.metricMatrix_inv_differentiableAt",
    "KAWA.chernSymbol_differentiableAt",
    "_private.LeanGeometry.Geometry.Kahler.TraceDerivatives.0.KAWA.relativeMetricDerivative_differentiableAt",
    "KAWA.chernFrame_compatibility",
    "KAWA.sq_deriv_calabiEnergy_le",
    "KAWA.gradientNormSq_calabiFunction_le",
    "KAWA.IsKahlerRicciFlow.hasDerivWithinAt_metricMatrix",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiTime.0.KAWA.time_wirtinger",
    "KAWA.IsKahlerRicciFlow.hasDerivAt_chernSymbol",
    "KAWA.IsKahlerRicciFlow.hasDerivAt_connectionDifference",
    "KAWA.IsKahlerRicciFlow.hasDerivAt_calabiEnergy",
    "KAWA.complexLaplacian_eq_trace",
    "KAWA.metricTrace_apply",
    "KAWA.complexLaplacian_apply",
    "KAWA.complexLaplacian_frame",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiSpace.0.KAWA.smooth_relative",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiSpace.0.KAWA.smooth_moving",
    "KAWA.sndFDeriv_calabiEnergy",
    "KAWA.complexLaplacian_calabiFunction",
    "KAWA.IsKahlerRicciFlow.calabi_heat_identity",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiCancellation.0.KAWA.covariant_center",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiConnection.0.KAWA.lower_frame",
    "KAWA.calabi_tensor_second",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiCancellation.0.KAWA.second_variation",
    "KAWA.kahlerVolume_apply",
    "KAWA.ricciForm.eq_1",
    "KAWA.ricciForm_apply",
    "KAWA.metricMatrix_log_det_smooth",
    "KAWA.ricciForm_matrix_levi",
    "KAWA.metricMatrix_log_det_fderiv",
    "KAWA.chernSymbol_trace",
    "KAWA.ricciTensor_trace",
    "KAWA.ricciTensor_levi",
    "KAWA.ricciForm_matrix",
    "KAWA.chernSymbol_symm",
    "KAWA.chernCurvature_coordinates",
    "KAWA.chernCurvature_symm",
    "KAWA.loweredCurvature_symm",
    "KAWA.loweredCurvature_product",
    "KAWA.loweredCurvature_formula",
    "KAWA.loweredCurvature_bar_symm",
    "KAWA.loweredCurvature_pair",
    "KAWA.ricciForm_matrix_contracted",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiMetric.0.KAWA.metric_frame_first",
    "KAWA.wirtingerBar_wirtinger_chernFrame_metric",
    "KAWA.sum_frame_hessian_chernFrame_metric",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiCancellation.0.KAWA.spatial_variation",
    "KAWA.IsKahlerRicciFlow.calabi_heat_connection",
    "KAWA.IsKahlerRicciFlow.calabi_heat_le_connection",
    "KAWA.chernSymbol_smooth",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiMixed.0.KAWA.frame_regularity",
    "KAWA.chernCurvature_smooth",
    "KAWA.chernCurvature_differentiableAt",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiMixed.0.KAWA.bar_frame_germ",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiMixed.0.KAWA.mixed_frame",
    "KAWA.connectionFrameLaplacian_eq",
    "KAWA.metricMatrix_inv_fderiv",
    "_private.LeanGeometry.Geometry.Kahler.TraceDerivatives.0.KAWA.metricMatrix_inv_wirtinger",
    "_private.LeanGeometry.Geometry.Kahler.ChernBianchi.0.KAWA.chernSymbol_derivative",
    "_private.LeanGeometry.Geometry.Kahler.ChernBianchi.0.KAWA.chernSymbol_maurer_cartan",
    "_private.LeanGeometry.Geometry.Kahler.ChernBianchi.0.KAWA.chernCurvature_wirtinger",
    "KAWA.chernCurvature_bianchi",
    "KAWA.chernCovDerivative_symm",
    "_private.LeanGeometry.Geometry.Kahler.ContractedBianchi.0.KAWA.covariant_trace",
    "_private.LeanGeometry.Geometry.Kahler.ContractedBianchi.0.KAWA.ricci_up",
    "_private.LeanGeometry.Geometry.Kahler.ContractedBianchi.0.KAWA.covariant_ricci._abel_1_1",
    "_private.LeanGeometry.Geometry.Kahler.ContractedBianchi.0.KAWA.covariant_ricci",
    "KAWA.contracted_chern_bianchi",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiBackground.0.KAWA.IsKahlerRicciFlow.connection_heat_background._abel_1_2",
    "KAWA.IsKahlerRicciFlow.connection_heat_background",
    "KAWA.IsKahlerRicciFlow.calabi_heat_le_background",
    "KAWA.calabiDirectionSq_nonneg",
    "KAWA.calabiDissipation_nonneg",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiUniform.0.KAWA.energy_deriv_eq",
    "KAWA.calabiEnergy_nonneg",
    "KAWA.calabiFunction_nonneg",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiBackgroundBound.0.KAWA.background_differentiable",
    "_private.LeanGeometry.Geometry.Kahler.ChartNorm.0.KAWA.slab_nonneg",
    "_private.LeanGeometry.Geometry.Kahler.ChartNorm.0.KAWA.slab_pair_upper",
    "_private.LeanGeometry.Geometry.Kahler.ChartNorm.0.KAWA.slab_pair_bound",
    "KAWA.chartNorm_le_of_metric_upper",
    "KAWA.exists_metric_inverse_bound",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiDerivative.0.KAWA.relative_bound",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiBackgroundBound.0.KAWA.symbol_bound",
    "KAWA.exists_background_contraction_bound",
    "KAWA.isKahler_iff_sphere",
    "_private.LeanGeometry.Geometry.Kahler.MetricTracePositive.0.KAWA.metricTrace_gram",
    "KAWA.metricTrace_nonneg",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiCutoff.0.KAWA.trace_variation_nonneg",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiCutoff.0.KAWA.contract_laplacian",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiCutoff.0.KAWA.contract_gradient",
    "KAWA.gradientNormSq.congr_simp",
    "KAWA.complexLaplacian_mul_self",
    "KAWA.loweredCurvature_entry_smooth",
    "_private.LeanGeometry.Geometry.Kahler.BackgroundCurvature.0.KAWA.continuousAt_curvatureCoefficient",
    "_private.LeanGeometry.Geometry.Kahler.BackgroundCurvature.0.KAWA.local_curvature_bound",
    "KAWA.complexLaplacian_coordinates",
    "KAWA.complexLaplacian_metricTrace",
    "KAWA.contraction_trace_ricci",
    "KAWA.wirtinger_relative_trace",
    "_private.LeanGeometry.Geometry.Kahler.TraceDerivatives.0.KAWA.metricMatrix_inv_wirtingerBar",
    "KAWA.wirtingerBar_relativeMetricDerivative",
    "_private.LeanGeometry.Geometry.Kahler.TraceDerivatives.0.KAWA.relativeMetricDerivative_adjoint_inv",
    "KAWA.wirtingerBar_wirtinger_relative_trace",
    "KAWA.relative_trace_laplacian",
    "KAWA.metricTrace_self",
    "KAWA.metricTrace_le_of_form_le",
    "KAWA.calabiEnergy_le_trace",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiControl.0.KAWA.trace_time_reference",
    "_private.LeanGeometry.KahlerRicciFlow.TraceBarrier.0.KAWA.trace_on_chart",
    "KAWA.SmoothMetricFamily.continuousOn_metricTrace",
    "KAWA.smooth_maximum",
    "KAWA.complexLaplacian_maximum",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiLocal.0.KAWA.trace_time_diff",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiCutoff.0.KAWA.cutoff_laplacian",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiCutoff.0.KAWA.cutoff_heat",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiIntrinsic.0.KAWA.relative_raised",
    "KAWA.relativeMetricDerivative_change",
    "KAWA.backgroundFirstNorm_apply",
    "KAWA.backgroundFirstNorm_le",
    "_private.LeanGeometry.KahlerRicciFlow.CalabiIntrinsic.0.KAWA.backgroundFirstNorm_le_of_bounds",
    "KAWA.exists_chart_derivative_sq_bound_of_metric_upper",
    "KAWA.exists_chart_derivative_bound_of_calabiEnergy"]
  for label in group do
    let key := label.splitOn "." |>.foldl (fun n part =>
      match part.toNat? with
      | some i => Name.num n i
      | none => Name.str n part) Name.anonymous
    let some info := source.find? key | throwError "Missing {label}"
    let some body := info.value? (allowOpaque := true) | throwError "No value for {label}"
    let dest := (privateToUserName key).replacePrefix `KAWA `KAWA.OpenDomain
    let mut ty := info.type
    let mut pos := 0
    for _ in [:info.type.getForallArity] do
      let .forallE _ a b _ := ty | break
      if a.isAppOf ``CompactSpace then break
      pos := pos + 1
      ty := b
    unless ty.isForall && ty.bindingDomain!.isAppOf ``CompactSpace do
      throwError "Missing compactness binder in {key}"
    let transform := fun (input : Expr) => Id.run do
      let mut current := input
      for _ in [:64] do
        let next := current.replace fun e => do
          let .const n ls := e.getAppFn | none
          let some (m,i) := table.find? n | none
          guard (e.getAppNumArgs == i + 1)
          return mkAppN (.const m ls) (e.getAppArgs.pop)
        if next == current then break
        current := next
      return current
    let mut pair := #[]
    for expr in #[info.type, body] do
      let mut cur := transform expr
      let mut head := #[]
      for _ in [:pos] do
        unless cur.isLambda || cur.isForall do throwError "Short abstraction in {key}"
        head := head.push cur
        cur := cur.bindingBody!
      unless cur.isLambda || cur.isForall do throwError "No abstraction in {key}"
      cur := cur.bindingBody!
      if cur.hasLooseBVar 0 then
        throwError "Proof genuinely uses compactness at {key}"
      cur := cur.lowerLooseBVars 1 1
      for prev in head.reverse do
        cur := if prev.isLambda then prev.updateLambdaE! prev.bindingDomain! cur
          else prev.updateForallE! prev.bindingDomain! cur
      pair := pair.push cur
    unless pair.size == 2 do throwError "No transformed value for {key}"
    let val : ConstantVal := ⟨dest, info.levelParams, pair[0]!⟩
    let decl ← match info with
      | .thmInfo _ => pure <| Declaration.thmDecl { val with value := pair[1]! }
      | .defnInfo v => pure <| Declaration.defnDecl { val with value := pair[1]!, hints := v.hints, safety := .safe }
      | _ => throwError "Unexpected declaration {key}"
    liftCoreM (addDecl decl (forceExpose := true))
    table := table.insert key (dest, pos)
