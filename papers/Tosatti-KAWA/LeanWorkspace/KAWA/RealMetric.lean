module

public import LeanWorkspace.KAWA.RealModel
public import LeanWorkspace.KAWA.PositiveForms
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

public section
namespace KAWA
open Bundle Manifold IsManifold ContinuousLinearMap ContinuousAlternatingMap Complex Filter Set
open scoped Topology Manifold ContDiff
noncomputable section

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "W" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)

/-- Send a real two-form to the real bilinear form (u,v) ↦ ω(u,iv) on
the Euclidean chart model, using the original complex coordinates. -/
@[expose] def realMetricPairing : W →L[ℝ] Bilin :=
  let Q : E →L[ℝ] V := (euclideanModelEquiv n).symm.toContinuousLinearMap
  let C : W →L[ℝ] V →L[ℝ] (V [⋀^Fin 1]→L[ℝ] ℝ) :=
    (curryLeftLI (n := 1)).toContinuousLinearMap
  let D : (V [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] V →L[ℝ] ℝ :=
    (ofSubsingletonLIE (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let K : (V [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
    ((compL ℝ E V ℝ).flip (I • Q)).comp D
  let U : W →L[ℝ] V →L[ℝ] E →L[ℝ] ℝ :=
    (compL ℝ V (V [⋀^Fin 1]→L[ℝ] ℝ) (E →L[ℝ] ℝ) K).comp C
  let F : (V →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] Bilin := Q.precomp (E →L[ℝ] ℝ)
  F.comp U

theorem realMetricPairing_apply (a : W) (u v : E) :
    realMetricPairing a u v =
      a ![(euclideanModelEquiv n).symm u, I • (euclideanModelEquiv n).symm v] := by
  change a (Matrix.vecCons ((euclideanModelEquiv n).symm u)
    (fun _ : Fin 1 => I • (euclideanModelEquiv n).symm v)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

attribute [local instance] realEuclideanModel_manifold

/-- The inverse trivialization converts tangent components from the reference
chart at p into the preferred chart at x by the complex transition derivative. -/
theorem realModel_symmL {p x : X} (hx : x ∈ (chartAt V p).source) (u : E) :
    (euclideanModelEquiv n).symm ((trivializationAt E (TangentSpace J) p).symmL ℝ x u) =
      fderiv ℂ (chartAt V x ∘ (chartAt V p).symm) (chartAt V p x)
        ((euclideanModelEquiv n).symm u) := by
  have ht : (chartAt V p).symm (chartAt V p x) ∈ (chartAt V x).source := by
    rw [(chartAt V p).left_inv hx]
    exact mem_chart_source _ _
  have hd := (chart_change_contDiffAt (achart V p) (achart V x)
    ((chartAt V p).map_source hx) ht).differentiableAt (by simp)
  rw [TangentBundle.symmL_trivializationAt_eq_core hx,
    tangentBundleCore_coordChange_achart, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  change (euclideanModelEquiv n).symm
    (fderiv ℝ ((euclideanModelEquiv n) ∘ ((chartAt V x ∘ (chartAt V p).symm) ∘
      (euclideanModelEquiv n).symm)) ((euclideanModelEquiv n) (chartAt V p x)) u) = _
  rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  change DifferentiableAt ℂ (chartAt V x ∘ (chartAt V p).symm) (chartAt V p x) at hd
  rw [hd.fderiv_restrictScalars ℝ]
  rfl

/-- Coefficients at the preferred chart of x, evaluated on tangent vectors. -/
@[expose] def realMetricAt (w : ↥(closedForms n X)) (x : X) :
    TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] ℝ :=
  realMetricPairing (w.val (achart V x) (chartAt V x x))

omit [IsManifold 𝓘(ℂ, V) ω X] in
theorem realMetricAt_apply (w : ↥(closedForms n X)) (x : X) (u v : TangentSpace J x) :
    realMetricAt w x u v =
      w.val (achart V x) (chartAt V x x)
        ![(euclideanModelEquiv n).symm u, I • (euclideanModelEquiv n).symm v] :=
  realMetricPairing_apply _ u v

omit [IsManifold 𝓘(ℂ, V) ω X] in
theorem realMetricAt_symm (w : ↥(closedForms n X)) (x : X) (u v : TangentSpace J x) :
    realMetricAt w x u v = realMetricAt w x v u := by
  let e := achart V x
  obtain ⟨A,hA,ha⟩ := (w.property.2.1 e _ (e.val.map_source (mem_chart_source V x))).2.2
  change ∀ u v : V, w.val (achart V x) (chartAt V x x) ![u, v] = _ at ha
  rw [realMetricAt_apply, realMetricAt_apply, ha, ha, Matrix.mulVec_smul,
    Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    I_mul_im, I_mul_im, ← star_hermitian_pairing hA, Complex.star_def, conj_re]

theorem realMetricAt_chart (w : ↥(closedForms n X)) {p x : X}
    (hx : x ∈ (chartAt V p).source) (u v : E) :
    realMetricAt w x ((trivializationAt E (TangentSpace J) p).symmL ℝ x u)
      ((trivializationAt E (TangentSpace J) p).symmL ℝ x v) =
      realMetricPairing (w.val (achart V p) (chartAt V p x)) u v := by
  have ht : (chartAt V p).symm (chartAt V p x) ∈ (chartAt V x).source := by
    rw [(chartAt V p).left_inv hx]
    exact mem_chart_source _ _
  have hg := w.property.2.2 (achart V p) (achart V x) _ ((chartAt V p).map_source hx)
    ht ((euclideanModelEquiv n).symm u) (I • (euclideanModelEquiv n).symm v)
  rw [realMetricAt_apply, realModel_symmL hx, realModel_symmL hx, realMetricPairing_apply]
  change w.val (achart V p) (chartAt V p x) _ =
    w.val (achart V x) (chartAt V x ((chartAt V p).symm (chartAt V p x))) _ at hg
  rw [(chartAt V p).left_inv hx, map_smul] at hg
  exact hg.symm

set_option maxHeartbeats 500000 in
private theorem realMetricAt_contMDiff (w : ↥(closedForms n X)) :
    ContMDiff J ((J).prod 𝓘(ℝ, Bilin)) ∞
      (fun x ↦ TotalSpace.mk' Bilin («E» := fun y : X =>
        TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) x (realMetricAt w x)) := by
  intro p
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
  let e : Chart n X := achart V p
  have he : ContMDiffAt J 𝓘(ℝ, V) ∞ (chartAt V p) p :=
    (ContinuousLinearEquiv.contMDiffAt_transContinuousLinearEquiv_left
      (euclideanModelEquiv n)).2 (contMDiffAt_of_mem_maximalAtlas
        (subset_maximalAtlas e.property) (mem_chart_source _ _))
  have hw := (w.property.2.1 e _ (e.val.map_source (mem_chart_source V p))).1
  have hB : ContDiff ℝ ∞ (realMetricPairing (n := n)) :=
    ContinuousLinearMap.contDiff («E» := W) (F := Bilin) _
  have hc : ContMDiffAt J 𝓘(ℝ, Bilin) ∞
      (fun x : X ↦ realMetricPairing (w.val e (chartAt V p x))) p :=
    (hB.contDiffAt.comp (chartAt V p p) hw).comp_contMDiffAt he
  apply hc.congr_of_eventuallyEq
  filter_upwards [(chartAt V p).open_source.mem_nhds (mem_chart_source V p)] with x hx
  have ht : x ∈ (trivializationAt E (TangentSpace J) p).baseSet := hx
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [inCoordinates_apply_eq₂ ht ht (Set.mem_univ _)]
  change Trivialization.linearMapAt ℝ (Bundle.Trivial.trivialization X ℝ) x _ = _
  rw [Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply]
  have hv := realMetricAt_chart w hx u v
  rw [Trivialization.symmL_apply _ ht, Trivialization.symmL_apply _ ht] at hv
  exact hv

private theorem bounded_metric_ball (b : Bilin) (hp : ∀ v : E, v ≠ 0 → 0 < b v v) :
    Bornology.IsVonNBounded ℝ {v : E | b v v < 1} := by
  have hc : Continuous (fun v : E => b v v) := b.continuous.clm_apply continuous_id
  obtain ⟨c,hc₀,hc'⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le' hc.continuousOn
    (a := (0 : ℝ)) (fun v hv => hp v (norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp hv).trans_ne one_ne_zero)))
  rw [NormedSpace.isVonNBounded_iff']
  refine ⟨Real.sqrt (1 / c), fun v hv => ?_⟩
  by_cases h : v = 0
  · simp [h]
  have hd := hc' (‖v‖⁻¹ • v)
    (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) h))
  have hb : c * ‖v‖ ^ 2 ≤ b v v := by
    have hscale (u : E) : b (‖v‖ • u) (‖v‖ • u) = ‖v‖ ^ 2 * b u u := by
      rw [map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul, sq, mul_assoc]
    have hu := mul_le_mul_of_nonneg_left hd (sq_nonneg ‖v‖)
    rw [← hscale, smul_inv_smul₀ (norm_ne_zero_iff.mpr h), mul_comm _ c] at hu
    exact hu
  rw [Real.le_sqrt (norm_nonneg _) (by positivity), le_div_iff₀ hc₀, mul_comm]
  exact hb.trans (le_of_lt hv)

variable [CompactSpace X] [T2Space X] {w : ↥(closedForms n X)}

theorem realMetricAt_pos (hw : IsKahler w) (x : X) (u : TangentSpace J x) (hu : u ≠ 0) :
    0 < realMetricAt w x u u := by
  rw [realMetricAt_apply]
  exact hw (achart V x) _ ((chartAt V x).map_source (mem_chart_source V x))
    _ ((euclideanModelEquiv n).symm.map_ne_zero_iff.mpr hu)

/-- The real Riemannian metric associated to a Kähler form. -/
def realMetric (hw : IsKahler w) :
    Bundle.ContMDiffRiemannianMetric J ∞ E (TangentSpace J : X → Type _) where
  inner := realMetricAt w
  symm := realMetricAt_symm w
  pos := realMetricAt_pos hw
  isVonNBounded x := bounded_metric_ball (realMetricAt w x) (realMetricAt_pos hw x)
  contMDiff := realMetricAt_contMDiff w

theorem realMetric_inner (hw : IsKahler w) (x : X) (u v : TangentSpace J x) :
    (realMetric hw).inner x u v =
      w.val (achart V x) (chartAt V x x)
        ![(euclideanModelEquiv n).symm u, I • (euclideanModelEquiv n).symm v] :=
  realMetricAt_apply w x u v

theorem realMetric_inner_chart (hw : IsKahler w) {p x : X}
    (hx : x ∈ (chartAt V p).source) (u v : E) :
    (realMetric hw).inner x ((trivializationAt E (TangentSpace J) p).symmL ℝ x u)
      ((trivializationAt E (TangentSpace J) p).symmL ℝ x v) =
      w.val (achart V p) (chartAt V p x)
        ![(euclideanModelEquiv n).symm u, I • (euclideanModelEquiv n).symm v] :=
  (realMetricAt_chart w hx u v).trans (realMetricPairing_apply _ _ _)

end
end KAWA
