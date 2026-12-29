module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # Nonlinear openness by bounded corrections on a smooth subspace -/

public section
noncomputable section
namespace KAWA.Elliptic
open Filter Set Metric
open scoped Topology NNReal
set_option maxHeartbeats 1300000
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Only the successive corrections need to be available on the regular
class. Completeness is required of the ambient space, and the solution
lies in the closure of the regular class. -/
theorem open_by_corrections [CompleteSpace E] (F : E → Y) (L : E →L[ℝ] Y)
    (h : HasStrictFDerivAt F L 0) (hz : F 0 = 0) (B : E → Prop) (hb : B 0)
    (C : ℝ) (hc : 0 < C) (S : Y → Prop) (U : Set E) (hu : U ∈ 𝓝 0)
    (hi : ∀ᶠ x in 𝓝 (0 : E), B x → ∀ y, S y → ∃ z, B (x+z) ∧
      L z = y - F x ∧ ‖z‖ ≤ C*‖y - F x‖) :
    ∀ᶠ y in 𝓝 (0 : Y), S y → ∃ x ∈ U ∩ closure {x | B x}, F x = y := by
  let ε : ℝ≥0 := ⟨1 / (2*C), by positivity⟩
  have hp : 0 < ε := by change (0:ℝ) < 1 / (2*C); positivity
  obtain ⟨s,hs,ha⟩ := h.approximates_deriv_on_nhds (Or.inr hp)
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem hu hs) hi)
  have hs' (x : E) (hx : ‖x‖ ≤ r) := hr' (show x ∈ closedBall 0 r by
    rwa [mem_closedBall,dist_zero_right])
  have ht : ContinuousAt (fun y : Y ↦ 2*C*‖y‖) 0 :=
    continuousAt_const.mul continuousAt_id.norm
  filter_upwards [ht.eventually (gt_mem_nhds (show 2*C*‖(0:Y)‖ < r by simpa using hr))] with y hy sy
  let W := {x : E // B x ∧ ‖x‖ + 2*C*‖y - F x‖ ≤ r}
  have small (x : W) : ‖x.val‖ ≤ r :=
    le_trans (le_add_of_nonneg_right (by positivity)) x.property.2
  have step (x : W) : ∃ w : W, dist x.val w.val ≤ C*‖y-F x.val‖ ∧
      ‖y-F w.val‖ ≤ ‖y-F x.val‖ * (1/2:ℝ) := by
    obtain ⟨z,hz',he,hn⟩ := (hs' _ (small x)).2 x.property.1 y sy
    have hx := x.property.2
    have ha' : ‖x.val+z‖ ≤ r := by
      nlinarith only [hx, hn, norm_nonneg z, norm_add_le x.val z]
    have hq := ha _ (hs' _ ha').1.2 _ (hs' _ (small x)).1.2
    rw [add_sub_cancel_left, he, sub_sub_sub_cancel_right, norm_sub_rev] at hq
    have hl : ‖y-F (x.val+z)‖ ≤ ‖y-F x.val‖ * (1/2:ℝ) := by
      refine hq.trans ((mul_le_mul_of_nonneg_left hn hp.le).trans (le_of_eq ?_))
      change 1/(2*C) * _ = _
      field_simp
    have hm : ‖x.val+z‖ + 2*C*‖y-F (x.val+z)‖ ≤ r := by
      nlinarith only [hx,hn,norm_add_le x.val z,mul_le_mul_of_nonneg_left hl hc.le]
    refine ⟨⟨x.val+z,hz',hm⟩,?_,hl⟩
    simpa [dist_eq_norm] using hn
  choose next hnext using step
  let a : W := ⟨0,hb,by simpa [hz] using hy.le⟩
  let u : ℕ → W := Nat.rec a (fun _ x ↦ next x)
  let v (j : ℕ) := (u j).val
  have err (j : ℕ) : ‖y-F (v j)‖ ≤ ‖y‖*(1/2:ℝ)^j := by
    induction j with
    | zero => change ‖y-F 0‖ ≤ _; simp [hz]
    | succ j ih =>
      rw [pow_succ, ← mul_assoc]
      exact (hnext (u j)).2.trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (f := v) (1/2:ℝ) (C*‖y‖) (by norm_num) (fun j ↦ by
      rw [mul_assoc]
      exact (hnext (u j)).1.trans (mul_le_mul_of_nonneg_left (err j) hc.le)))
  have hxr := hs' x (le_of_tendsto hx.norm (Eventually.of_forall fun j ↦ small (u j)))
  refine ⟨x,⟨hxr.1.1,mem_closure_of_tendsto hx (Eventually.of_forall fun j ↦
    (u j).property.1)⟩,?_⟩
  have hf : Tendsto (fun j ↦ F (v j)) atTop (𝓝 (F x)) :=
    (ha.continuousOn x hxr.1.2).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hx, Eventually.of_forall fun j ↦ (hs' _ (small (u j))).1.2⟩)
  have hzero : ‖y-F x‖ ≤ 0 := by
    have ht' := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
    simpa using le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hf).norm
      (ht'.const_mul ‖y‖) (Eventually.of_forall err)
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hzero)).symm

end KAWA.Elliptic
