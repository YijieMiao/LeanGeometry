module

public import MixedInvarianceChart
public import MixedInvariance
import LeanGeometry.Geometry.Kahler.GlobalPotential
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Chart independence for every projected covariant jet

The fixed background need only be positive on an open part of the
manifold. All choices of type in all slots are permitted, including the
slots of the underlying two-tensor.
-/

public section
noncomputable section
namespace KAWA.RealChart

open Complex Function Set
open scoped Manifold ContDiff

variable {n m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {U : Set X}
local notation "V" => (Fin n → ℂ)

/-- A tensor pullback law on a single chart overlap identifies every
mixed norm, assuming positivity of the metric only at the point. -/
theorem chart_mixedNorm_change (g : ↥(closedForms n X)) (e f : Chart n X)
    {x : X} (he : x ∈ e.val.source) (hf : x ∈ f.val.source)
    (hp : ∀ a : Chart n X, x ∈ a.val.source →
      ∀ v : V, v ≠ 0 → 0 < g.val a (a.val x) ![v,I • v])
    {T S : V [×m]→L[ℝ] ℝ}
    (hT : ∀ w, T w = S (fderiv ℝ (f.val ∘ e.val.symm) (e.val x) ∘ w))
    (σ : Fin m → Bool) :
    mixedNorm (chartMetric g e (e.val x)) (chartJ n) σ T =
      mixedNorm (chartMetric g f (f.val x)) (chartJ n) σ S := by
  have hz := e.val.map_source he
  have hy : e.val.symm (e.val x) ∈ f.val.source := by rwa [e.val.left_inv he]
  have hpos (a : Chart n X) (ha : x ∈ a.val.source) :
      ∀ v ≠ 0, 0 < chartMetric g a (a.val x) v v := by
    intro v hv
    rw [chartMetric_apply g a (a.val.map_source ha)]
    exact hp a ha v hv
  have hd := (chart_change_contDiffAt e f hz hy).differentiableAt (by simp)
  have hs : Surjective (fderiv ℝ (f.val ∘ e.val.symm) (e.val x)) := by
    rw [hd.fderiv_restrictScalars ℝ]
    exact (chartTransition_invertible e f x he hf).surjective
  have hmetric (u v : V) := chartMetric_change g e f hz hy u v
  simp only [e.val.left_inv he] at hmetric
  exact mixedNorm_change hs (chartMetric_symm g e hz) (hpos e he) (hpos f hf)
    hmetric (chartJ_change e f hz hy) hT σ

/-- Every mixed component of the real covariant derivatives of the
two-form has a norm independent of the chart, for all orders. -/
theorem chartForm_mixedNorm_change (g : ↥(closedForms n X)) (ho : IsOpen U)
    (hp : ∀ a : Chart n X, ∀ z ∈ a.val.target, a.val.symm z ∈ U →
      ∀ v : V, v ≠ 0 → 0 < g.val a z ![v,I • v])
    (w : ↥(closedForms n X)) (e f : Chart n X)
    {x : X} (hx : x ∈ U) (he : x ∈ e.val.source) (hf : x ∈ f.val.source)
    (j : ℕ) (σ : Fin (2+j) → Bool) :
    let P := covariantJet (christoffel (chartMetric g e)) (chartForm w e) j (e.val x)
    let Q := covariantJet (christoffel (chartMetric g f)) (chartForm w f) j (f.val x)
    mixedNorm (chartMetric g e (e.val x)) (chartJ n) σ P =
      mixedNorm (chartMetric g f (f.val x)) (chartJ n) σ Q := by
  exact chart_mixedNorm_change g e f he hf
    (fun a ha ↦ hp a _ (a.val.map_source ha) (by rwa [a.val.left_inv ha]))
    (chartForm_covariantJet_change g ho hp w e f hx he hf j).1 σ

/-- Every mixed component of the associated metric derivatives also
has a norm independent of the chart. -/
theorem chartMetric_mixedNorm_change (g : ↥(closedForms n X)) (ho : IsOpen U)
    (hp : ∀ a : Chart n X, ∀ z ∈ a.val.target, a.val.symm z ∈ U →
      ∀ v : V, v ≠ 0 → 0 < g.val a z ![v,I • v])
    (w : ↥(closedForms n X)) (e f : Chart n X)
    {x : X} (hx : x ∈ U) (he : x ∈ e.val.source) (hf : x ∈ f.val.source)
    (j : ℕ) (σ : Fin (2+j) → Bool) :
    let P := covariantJet (christoffel (chartMetric g e))
      (bilinearTensor V ∘ chartMetric w e) j (e.val x)
    let Q := covariantJet (christoffel (chartMetric g f))
      (bilinearTensor V ∘ chartMetric w f) j (f.val x)
    mixedNorm (chartMetric g e (e.val x)) (chartJ n) σ P =
      mixedNorm (chartMetric g f (f.val x)) (chartJ n) σ Q := by
  exact chart_mixedNorm_change g e f he hf
    (fun a ha ↦ hp a _ (a.val.map_source ha) (by rwa [a.val.left_inv ha]))
    (chartMetric_covariantJet_change g ho hp w e f hx he hf j).1 σ

end KAWA.RealChart
