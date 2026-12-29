module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.MeasureTheory.Integral.Prod

/-! # Smooth dependence of a finite measure integral on a manifold parameter

The measure on the compact manifold may be singular. The order of
differentiation is arbitrary, with derivatives computed in a chart.
-/

public section
namespace KAWA.Yau
open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 1800000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {U : Set V}

private theorem param_smooth (hU : IsOpen U) {F : V → X → W}
    (hF : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, W) ∞ F.uncurry (U ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, V →L[ℝ] W) ∞
      (fun p : V × X ↦ fderiv ℝ (fun v ↦ F v p.2) p.1) (U ×ˢ univ) := by
  intro p hp
  have hmap : ContMDiffAt ((𝓘(ℝ, V).prod I).prod 𝓘(ℝ, V)) (𝓘(ℝ, V).prod I) ∞
      (fun q : (V × X) × V ↦ (q.2, q.1.2)) (p, p.1) := by
    refine contMDiffAt_snd.prodMk ?_
    exact contMDiffAt_snd.comp _ contMDiffAt_fst
  have hd : ContMDiffAt ((𝓘(ℝ, V).prod I).prod 𝓘(ℝ, V)) 𝓘(ℝ, W) ∞
      (fun q : (V × X) × V ↦ F q.2 q.1.2) (p, p.1) :=
    ContMDiffAt.comp (p, p.1) (hF.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hp)) hmap
  have h := ContMDiffAt.mfderiv (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, W))
    (n := ∞) (m := ∞) (x₀ := p)
    (fun (q : V × X) (v : V) ↦ F v q.2) (fun q ↦ q.1) hd contMDiffAt_fst (by simp)
  rw [inTangentCoordinates_model_space (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, W))
    (f := fun q : V × X ↦ q.1) (g := fun q ↦ F q.1 q.2)
    (ϕ := fun q ↦ mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) (fun v ↦ F v q.2) q.1)] at h
  simp_rw [mfderiv_eq_fderiv] at h
  exact h.contMDiffWithinAt

variable [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompactSpace X]

private theorem integral_has_fderiv (ν : Measure X) [IsFiniteMeasure ν]
    (hU : IsOpen U) {F : V → X → W}
    (hF : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, W) ∞ F.uncurry (U ×ˢ univ))
    (v : V) (hv : v ∈ U) :
    HasFDerivAt (fun u ↦ ∫ x, F u x ∂ν)
      (∫ x, fderiv ℝ (fun u ↦ F u x) v ∂ν) v := by
  have hd (x : X) (_ : x ∈ (univ : Set X)) :
      DifferentiableOn ℝ (fun u ↦ F u x) U := by
    have h : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ (fun u ↦ F u x) U :=
      hF.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn fun _ hu ↦ ⟨hu, mem_univ x⟩
    exact (contMDiffOn_iff_contDiffOn.mp h).differentiableOn (by simp)
  simpa only [Measure.restrict_univ] using
    hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space
      (μ := ν) (F := F) (hU.mem_nhds hv) isCompact_univ (measure_ne_top ν univ)
      (Subset.refl _) hF.continuousOn hd (param_smooth hU hF).continuousOn

private theorem integral_contDiffOn_nat (ν : Measure X) [IsFiniteMeasure ν]
    (hU : IsOpen U) (k : ℕ) {F : V → X → W}
    (hF : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, W) ∞ F.uncurry (U ×ˢ univ)) :
    ContDiffOn ℝ k (fun u ↦ ∫ x, F u x ∂ν) U := by
  induction k generalizing W with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun v hv ↦ (integral_has_fderiv ν hU hF v hv).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨fun v hv ↦ (integral_has_fderiv ν hU hF v hv).differentiableAt.differentiableWithinAt,
      by simp, (ih (W := V →L[ℝ] W) (F := fun v x ↦ fderiv ℝ (fun u ↦ F u x) v)
        (param_smooth hU hF)).congr fun v hv ↦ (integral_has_fderiv ν hU hF v hv).fderiv⟩

private theorem integral_contDiffOn (ν : Measure X) [IsFiniteMeasure ν] (hU : IsOpen U)
    {F : V → X → W}
    (hF : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, W) ∞ F.uncurry (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun u ↦ ∫ x, F u x ∂ν) U :=
  contDiffOn_infty.mpr fun k ↦ integral_contDiffOn_nat ν hU k hF

/-- Convolution of any finite measure with a smooth kernel on a compact
boundaryless manifold is a smooth function. -/
theorem integral_contMDiff [I.Boundaryless] (ν : Measure X) [IsFiniteMeasure ν]
    {F : X → X → ℝ} (hF : ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞ F.uncurry) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ∫ x, F x y ∂ν) := by
  intro a
  let e := extChartAt I a
  let G := fun v x ↦ F x (e.symm v)
  have hU : IsOpen e.target := isOpen_extChartAt_target _
  have hm : ContMDiffOn (𝓘(ℝ, E).prod I) (I.prod I) ∞
      (fun p : E × X ↦ (p.2, e.symm p.1)) (e.target ×ˢ univ) :=
    contMDiffOn_snd.prodMk
      ((contMDiffOn_extChartAt_symm (I := I) a).comp contMDiffOn_fst (fun _ h ↦ h.1))
  have hg : ContMDiffOn (𝓘(ℝ, E).prod I) 𝓘(ℝ, ℝ) ∞ G.uncurry (e.target ×ˢ univ) :=
    hF.comp_contMDiffOn hm
  have hi := (integral_contDiffOn ν hU hg).contDiffAt (extChartAt_target_mem_nhds a)
  refine (hi.contMDiffAt.comp a contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt H a).open_source.mem_nhds (mem_chart_source H a)] with b hb
  have hb' : b ∈ e.source := by simpa only [e, extChartAt_source] using hb
  change (∫ x, F x b ∂ν) = ∫ x, F x (e.symm (e b)) ∂ν
  rw [e.left_inv hb']

omit [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] in
theorem kernel_pairing (ν μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {F : X → X → ℝ} (hF : Continuous F.uncurry) {g : X → ℝ} (hg : Continuous g) :
    (∫ x, ∫ y, F x y * g y ∂μ ∂ν) = ∫ y, g y * (∫ x, F x y ∂ν) ∂μ := by
  have h : Continuous (Function.uncurry fun x y ↦ F x y * g y) :=
    hF.mul (hg.comp continuous_snd)
  rw [integral_integral_swap_of_hasCompactSupport h (HasCompactSupport.of_compactSpace _)]
  simp_rw [integral_mul_const, mul_comm (g _)]

end KAWA.Yau
