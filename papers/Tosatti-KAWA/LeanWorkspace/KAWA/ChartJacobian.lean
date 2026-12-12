module

public import LeanWorkspace.KAWA.PositiveForms
public import LeanWorkspace.KAWA.GlobalPotential

/-! # The nowhere vanishing holomorphic Jacobian on a chart overlap -/

public section

namespace KAWA

open Matrix
open scoped ContDiff Manifold

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]

/-- Complex Jacobian of the transition from e to f. -/
@[expose] noncomputable def chartJac (e f : Chart n X) (z : V(n)) : ℂ :=
  (LinearMap.toMatrix' (fderiv ℂ (f.val ∘ e.val.symm) z).toLinearMap).det

variable [IsManifold 𝓘(ℂ, V(n)) ω X]

theorem chartJac_ne_zero (e f : Chart n X) {z : V(n)}
    (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) :
    chartJac e f z ≠ 0 := by
  have h := chartTransition_invertible e f (e.val.symm z) (e.val.map_target hz) hx
  rw [e.val.right_inv hz] at h
  unfold chartJac
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at huv
  exact h.injective huv

theorem chartJac_holomorphic (e f : Chart n X) {z : V(n)}
    (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) :
    ContDiffAt ℂ ω (chartJac e f) z := by
  have hd := (chart_change_contDiffAt e f hz hx).fderiv_right (m := ω) (by simp)
  unfold chartJac
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ ?_)
  exact contDiffAt_pi.mp (hd.clm_apply (contDiffAt_const (c := Pi.single i 1))) (σ i)

end KAWA
