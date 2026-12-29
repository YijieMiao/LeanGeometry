module

public import IntrinsicOrderKahler
public import IntrinsicOrderPullback
import LeanGeometry.Geometry.Kahler.GlobalPotential
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Chart independence of higher real derivatives of a Kähler form

These identities on overlaps require positivity of the fixed background
only on an open subset of the underlying complex manifold. Neither that
subset nor the ambient manifold needs to be compact.
-/

public section
noncomputable section
namespace KAWA.RealChart

open Function Set Complex
open scoped ContDiff Manifold Matrix.Norms.Elementwise

variable {n m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {U : Set X}
local notation "V" => (Fin n → ℂ)
local notation "Ten(" a ")" => (V [×a]→L[ℝ] ℝ)

/-- The real metric of a Kähler form pulls back by the real differential
of each chart transition. -/
theorem chartMetric_change (w : ↥(closedForms n X)) (e f : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hy : e.val.symm z ∈ f.val.source) (u v : V) :
    let A := fderiv ℝ (f.val ∘ e.val.symm) z
    chartMetric w e z u v =
      chartMetric w f (f.val (e.val.symm z)) (A u) (A v) := by
  dsimp only
  have hd := (chart_change_contDiffAt e f hz hy).differentiableAt (by simp)
  rw [chartMetric_apply w e hz,chartMetric_apply w f (f.val.map_source hy),
    w.property.2.2 e f z hz hy,map_smul,hd.fderiv_restrictScalars ℝ]
  rfl

/-- The real two-form itself pulls back without applying the complex
structure to the second argument. -/
theorem chartForm_change (w : ↥(closedForms n X)) (e f : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hy : e.val.symm z ∈ f.val.source) (v : Fin 2 → V) :
    chartForm w e z v =
      chartForm w f (f.val (e.val.symm z)) (fderiv ℝ (f.val ∘ e.val.symm) z ∘ v) := by
  have hd := (chart_change_contDiffAt e f hz hy).differentiableAt (by simp)
  have he : ![v 0,v 1] = v := by ext i; fin_cases i <;> rfl
  rw [chartForm_apply w e hz,chartForm_apply w f (f.val.map_source hy),
    hd.fderiv_restrictScalars ℝ]
  conv_lhs => rw [← he,w.property.2.2 e f z hz hy]
  congr 1
  ext i
  fin_cases i <;> rfl

set_option maxHeartbeats 800000 in
/-- A general tensor pullback on a holomorphic overlap induces the
same pullback on every real covariant jet, preserving its norm. -/
theorem chart_covariantJet_change (g : ↥(closedForms n X)) (ho : IsOpen U)
    (hp : ∀ a : Chart n X, ∀ z ∈ a.val.target, a.val.symm z ∈ U →
      ∀ v : V, v ≠ 0 → 0 < g.val a z ![v,I • v])
    (e f : Chart n X) {T S : V → Ten(m)}
    (hS : ContDiffOn ℝ ∞ S f.val.target)
    (hT : ∀ z ∈ e.val.target, e.val.symm z ∈ f.val.source →
      ∀ w, T z w = S (f.val (e.val.symm z)) (fderiv ℝ (f.val ∘ e.val.symm) z ∘ w))
    {x : X} (hx : x ∈ U) (he : x ∈ e.val.source) (hf : x ∈ f.val.source) (j : ℕ) :
    let P := covariantJet (christoffel (chartMetric g e)) T j (e.val x)
    let Q := covariantJet (christoffel (chartMetric g f)) S j (f.val x)
    (∀ w, P w = Q (fderiv ℝ (f.val ∘ e.val.symm) (e.val x) ∘ w)) ∧
      metricNorm (chartMetric g e (e.val x)) P = metricNorm (chartMetric g f (f.val x)) Q := by
  let φ := f.val ∘ e.val.symm
  let D := e.val.target ∩ e.val.symm ⁻¹' (f.val.source ∩ U)
  let W := f.val.target ∩ f.val.symm ⁻¹' U
  have hd : IsOpen D := e.val.isOpen_inter_preimage_symm (f.val.open_source.inter ho)
  have hw : IsOpen W := f.val.isOpen_inter_preimage_symm ho
  have ht : MapsTo φ D W := by
    intro z hz
    refine ⟨f.val.map_source hz.2.1,?_⟩
    change f.val.symm (f.val (e.val.symm z)) ∈ U
    rw [f.val.left_inv hz.2.1]
    exact hz.2.2
  have hφ : ContDiffOn ℝ ∞ φ D := by
    intro z hz
    exact (((chart_change_contDiffAt e f hz.1 hz.2.1).of_le (m := ∞)
      (by simp)).restrict_scalars ℝ).contDiffWithinAt
  have hs (z : V) (hz : z ∈ D) : Surjective (fderiv ℝ φ z) := by
    have hi := chartTransition_invertible e f _ (e.val.map_target hz.1) hz.2.1
    rw [e.val.right_inv hz.1] at hi
    have hφc : DifferentiableAt ℂ φ z :=
      (chart_change_contDiffAt e f hz.1 hz.2.1).differentiableAt (by simp)
    rw [hφc.fderiv_restrictScalars ℝ]
    exact hi.surjective
  have hpos (a : Chart n X) (z : V) (hz : z ∈ a.val.target) (hu : a.val.symm z ∈ U) :
      ∀ v ≠ 0, 0 < chartMetric g a z v v := by
    intro v hv
    rw [chartMetric_apply g a hz]
    exact hp a z hz hu v hv
  have heq (z : V) (hz : z ∈ D) := chartMetric_change g e f hz.1 hz.2.1
  have hjet := covariantJet_change (T := T) hd hw ht hφ hs
    ((contDiffOn_chartMetric g e).mono inter_subset_left)
    ((contDiffOn_chartMetric g f).mono inter_subset_left)
    (fun z hz ↦ hpos e z hz.1 hz.2.2) (fun z hz ↦ hpos f z hz.1 hz.2)
    (fun _ hz ↦ chartMetric_symm g f hz.1) heq (hS.mono inter_subset_left)
    (fun z hz ↦ hT z hz.1 hz.2.1) j
  have hz : e.val x ∈ D :=
    ⟨e.val.map_source he,by
      change e.val.symm (e.val x) ∈ f.val.source ∩ U
      rw [e.val.left_inv he]
      exact ⟨hf,hx⟩⟩
  have hJ := hjet (e.val x) hz
  have hN := metricNorm_change (hs _ hz) (chartMetric_symm g e hz.1)
    (hpos e _ hz.1 hz.2.2) (hpos f _ (ht hz).1 (ht hz).2) (heq _ hz) hJ
  have hφx : φ (e.val x) = f.val x := by simp [φ,e.val.left_inv he]
  rw [hφx] at hJ hN
  exact ⟨hJ,hN⟩

/-- All orders of the Kähler two-form and their real Hilbert norms
agree on overlaps. The background is fixed separately from the form. -/
theorem chartForm_covariantJet_change (g : ↥(closedForms n X)) (ho : IsOpen U)
    (hp : ∀ a : Chart n X, ∀ z ∈ a.val.target, a.val.symm z ∈ U →
      ∀ v : V, v ≠ 0 → 0 < g.val a z ![v,I • v])
    (w : ↥(closedForms n X)) (e f : Chart n X)
    {x : X} (hx : x ∈ U) (he : x ∈ e.val.source) (hf : x ∈ f.val.source) (j : ℕ) :
    let P := covariantJet (christoffel (chartMetric g e)) (chartForm w e) j (e.val x)
    let Q := covariantJet (christoffel (chartMetric g f)) (chartForm w f) j (f.val x)
    (∀ v, P v = Q (fderiv ℝ (f.val ∘ e.val.symm) (e.val x) ∘ v)) ∧
      metricNorm (chartMetric g e (e.val x)) P = metricNorm (chartMetric g f (f.val x)) Q := by
  have hS : ContDiffOn ℝ ∞ (chartForm w f) f.val.target :=
    (bilinearTensor V).contDiff.comp_contDiffOn
      ((matrixPair imCLM).contDiff.comp_contDiffOn (fun _ hz ↦
        (metricMatrix_smooth w f hz).contDiffWithinAt))
  exact chart_covariantJet_change g ho hp e f (T := chartForm w e) hS
    (fun _ hz hy ↦ chartForm_change w e f hz hy) hx he hf j

/-- All orders of the associated real metric and their Hilbert norms
also agree on overlaps with respect to a separate fixed background. -/
theorem chartMetric_covariantJet_change (g : ↥(closedForms n X)) (ho : IsOpen U)
    (hp : ∀ a : Chart n X, ∀ z ∈ a.val.target, a.val.symm z ∈ U →
      ∀ v : V, v ≠ 0 → 0 < g.val a z ![v,I • v])
    (w : ↥(closedForms n X)) (e f : Chart n X)
    {x : X} (hx : x ∈ U) (he : x ∈ e.val.source) (hf : x ∈ f.val.source) (j : ℕ) :
    let P := covariantJet (christoffel (chartMetric g e))
      (bilinearTensor V ∘ chartMetric w e) j (e.val x)
    let Q := covariantJet (christoffel (chartMetric g f))
      (bilinearTensor V ∘ chartMetric w f) j (f.val x)
    (∀ v, P v = Q (fderiv ℝ (f.val ∘ e.val.symm) (e.val x) ∘ v)) ∧
      metricNorm (chartMetric g e (e.val x)) P = metricNorm (chartMetric g f (f.val x)) Q := by
  exact chart_covariantJet_change g ho hp e f (T := bilinearTensor V ∘ chartMetric w e)
    ((bilinearTensor V).contDiff.comp_contDiffOn (contDiffOn_chartMetric w f))
    (fun _ hz hy v ↦ chartMetric_change w e f hz hy (v 0) (v 1)) hx he hf j

end KAWA.RealChart
