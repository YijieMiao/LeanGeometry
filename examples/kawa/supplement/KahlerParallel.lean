module

public import MixedInvarianceChart
import all LeanGeometry.Geometry.Kahler.ChernSymmetry
import Mathlib.Tactic.Linarith

/-!
# The background Levi-Civita derivative preserves complex types

Tosatti, KAWA §2.2 and §2.3. The Koszul formula and closedness of the
form cancel the mixed Christoffel terms. In particular restricting the
slots of the full covariant derivative to the respective complex types
uses the fixed background connection throughout.
-/

public section
noncomputable section
namespace KAWA.RealChart
open Matrix Complex Filter Set
open scoped Matrix.Norms.Elementwise Topology ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "J" => chartJ n
set_option maxHeartbeats 1100000

private theorem metric_direction (b : ↥(closedForms n X)) (e : Chart n X) {z : V}
    (hz : z ∈ e.val.target) (u v w : V) :
    fderiv ℝ (chartMetric b e) z u v w = fderiv ℝ (b.val e) z u ![v,J w] := by
  have he : (fun y ↦ chartMetric b e y v w) =ᶠ[𝓝 z] (fun y ↦ b.val e y ![v,J w]) := by
    filter_upwards [e.val.open_target.mem_nhds hz] with y hy
    exact chartMetric_apply b e hy v w
  have hd := (e.val.open_target.contDiffOn_iff.mp (contDiffOn_chartMetric b e) hz).differentiableAt
    (by simp)
  have hl := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).clm_apply
    (hasFDerivAt_const w z)
  have hr := (ContinuousAlternatingMap.apply ℝ V ℝ ![v,J w]).hasFDerivAt.comp z
      ((b.property.2.1 e z hz).1.differentiableAt (by simp)).hasFDerivAt
  have h := congrArg (fun f : V →L[ℝ] ℝ ↦ f u)
    (hl.fderiv.symm.trans ((he.fderiv_eq (𝕜 := ℝ)).trans hr.fderiv))
  simpa using h

private theorem metric_direction_rotated (b : ↥(closedForms n X)) (e : Chart n X) {z : V}
    (hz : z ∈ e.val.target) (u v w : V) :
    fderiv ℝ (chartMetric b e) z u v (J w) = -fderiv ℝ (b.val e) z u ![v,w] := by
  rw [metric_direction b e hz,chartJ_sq]
  have h := (fderiv ℝ (b.val e) z u).toAlternatingMap.map_update_neg ![v,w] (1 : Fin 2) w
  rw [show Function.update ![v,w] (1 : Fin 2) (-w) = ![v,-w] by
    funext i; fin_cases i <;> simp, show Function.update ![v,w] (1 : Fin 2) w = ![v,w] by
    funext i; fin_cases i <;> simp] at h
  exact h

/-- The endomorphism Γ(u,·) commutes with J. As J is constant in the
holomorphic chart this is precisely the parallelism equation. -/
theorem christoffel_chartJ (b : ↥(closedForms n X)) (e : Chart n X) {z : V}
    (hz : z ∈ e.val.target) (hp : ∀ v ≠ 0, 0 < chartMetric b e z v v) (u v : V) :
    christoffel (chartMetric b e) z u (J v) = J (christoffel (chartMetric b e) z u v) := by
  apply (positive_invertible hp).injective
  ext w
  have hskew (p : V) : chartMetric b e z (J p) w = -chartMetric b e z p (J w) := by
    have h := chartMetric_chartJ b e hz p (J w)
    rw [chartJ_sq,map_neg] at h
    rw [← h,neg_neg]
  rw [hskew,christoffel_pairing hp,christoffel_pairing hp,
    metric_direction_rotated b e hz u v w,metric_direction_rotated b e hz v u w,
    metric_direction_rotated b e hz w u v,metric_direction b e hz,
    metric_direction b e hz,metric_direction b e hz]
  have h₁ := closed_three b e hz v u w
  have h₂ := closed_three b e hz (J v) u (J w)
  have h₃ : fderiv ℝ (b.val e) z u ![J v,J w] = fderiv ℝ (b.val e) z u ![v,w] :=
    rotated b e hz u v w
  linarith only [h₁,h₂,h₃]

end KAWA.RealChart
