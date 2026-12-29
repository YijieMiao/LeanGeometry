module

public import CTGerms
public import LeanGeometry.Geometry.Complex.AnalyticSet
public import LeanGeometry.Geometry.Kahler.GlobalPotential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Local logarithmic models for Collins–Tosatti (2.1) -/

public section
noncomputable section
namespace KAWA.CT
open Set Filter
open scoped Topology
variable {X : Type*} [TopologicalSpace X] {x : X} {u v w : X → WithBot ℝ}
set_option maxHeartbeats 850000

open scoped ContDiff Manifold
variable {n : ℕ} [ChartedSpace (Fin n → ℂ) X]
local notation "E" => (Fin n → ℂ)
local notation "I" => 𝓘(ℂ,E)
local notation "J" => 𝓘(ℝ,E)

/-- Extend a positive multiple of the real logarithm across zero. -/
@[expose] def poleLog (δ r : ℝ) : WithBot ℝ := if r = 0 then ⊥ else ↑(δ * Real.log r)

theorem poleLog_bot {δ r : ℝ} : poleLog δ r = ⊥ ↔ r = 0 := by
  unfold poleLog
  split <;> simp_all only [iff_self, WithBot.coe_ne_bot]

theorem poleLog_continuousAt {δ : ℝ} (hδ : 0 < δ) {s : X → ℝ}
    (hs : ContinuousAt s x) (hn : ∀ y, 0 ≤ s y) :
    ContinuousAt (fun y ↦ poleLog δ (s y)) x := by
  by_cases hx : s x = 0
  · apply tendsto_order.mpr
    simp only [show poleLog δ (s x) = ⊥ from poleLog_bot.mpr hx]
    refine ⟨fun _ h ↦ False.elim (not_lt_bot h),?_⟩
    intro a ha
    obtain ⟨r,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ha)
    have hlt : s x < Real.exp (r/δ) := hx.trans_lt (Real.exp_pos _)
    filter_upwards [hs.eventually (gt_mem_nhds hlt)] with y hy
    by_cases hz : s y = 0
    · rwa [poleLog_bot.mpr hz]
    rw [poleLog,ite_eq_right hz,WithBot.coe_lt_coe,mul_comm,← lt_div_iff₀ hδ,
      Real.log_lt_iff_lt_exp ((hn y).lt_of_ne (Ne.symm hz))]
    exact hy
  apply (WithBot.continuous_coe.continuousAt.comp
    ((show ContinuousAt (fun _ : X ↦ δ) x from continuousAt_const).mul (hs.log hx))).congr
  filter_upwards [hs.eventually_ne hx] with y hy
  simp only [poleLog,ite_eq_right hy,Function.comp_apply,Pi.mul_apply]

variable {N : ℕ} {δ : ℝ} {f : Fin N → X → ℂ}

@[expose] def squareSum (f : Fin N → X → ℂ) (x : X) : ℝ := ∑ i, ‖f i x‖ ^ 2

omit [TopologicalSpace X] in
theorem squareSum_nonneg (f : Fin N → X → ℂ) (x : X) : 0 ≤ squareSum f x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [TopologicalSpace X] in
theorem squareSum_eq_zero : squareSum f x = 0 ↔ ∀ i, f i x = 0 := by
  rw [squareSum,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp

/-- The function-level weak logarithmic model of CT (2.1).
Smooth points can use one generator equal to 1. No positivity is assumed. -/
@[expose] def WeakModelAt (n : ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (u : X → WithBot ℝ) (x : X) : Prop :=
  ∃ (N : ℕ) (_ : 0 < N) (δ : ℝ) (_ : 0 < δ) (f : Fin N → X → ℂ),
    (∀ᶠ y in 𝓝 x, ∀ i, ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) ω (f i) y) ∧
    DiffAt u (fun y ↦ poleLog δ (squareSum f y)) x

/-- The smooth remainder is required on a neighbourhood, not just at x. -/
@[expose] def LogModelAt (n : ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (u : X → WithBot ℝ) (x : X) : Prop :=
  ∃ (N : ℕ) (_ : 0 < N) (δ : ℝ) (_ : 0 < δ) (f : Fin N → X → ℂ) (g : X → ℝ),
    ∀ᶠ y in 𝓝 x, (∀ i, ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) ω (f i) y) ∧
      ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ,ℝ) ∞ g y ∧ u y = poleLog δ (squareSum f y) + ↑(g y)

theorem LogModelAt.weak (h : LogModelAt n u x) : WeakModelAt n u x := by
  obtain ⟨m,hm,d,hd,F,g,h⟩ := h
  exact ⟨m,hm,d,hd,F,h.mono fun _ h ↦ h.1,g,
    h.mono fun _ h ↦ h.2.1.continuousAt,h.mono fun _ h ↦ h.2.2⟩

theorem WeakModelAt.transfer (h : WeakModelAt n v x) (hd : DiffAt u v x) :
    WeakModelAt n u x := by
  obtain ⟨m,hm,d,he,F,hF,h⟩ := h
  exact ⟨m,hm,d,he,F,hF,hd.trans h⟩

theorem WeakModelAt.continuousAt (h : WeakModelAt n u x) : ContinuousAt u x := by
  obtain ⟨m,hm,d,he,F,hF,h⟩ := h
  apply h.continuousAt
  apply poleLog_continuousAt he _ (squareSum_nonneg F)
  exact tendsto_finsetSum Finset.univ fun i _ ↦ ((hF.self_of_nhds i).continuousAt.norm.pow 2).tendsto

theorem weakModel_poles [IsManifold I ω X] [CompactSpace X] [T2Space X]
    (h : ∀ x, WeakModelAt n u x) : IsAnalyticSubvariety E {y | u y = ⊥} := by
  refine ⟨isClosed_eq (continuous_iff_continuousAt.mpr fun y ↦ (h y).continuousAt)
    continuous_const,?_⟩
  intro y _
  obtain ⟨m,hm,d,hd,F,hF,g,_,he⟩ := h y
  obtain ⟨U,hU,ho,hy⟩ := mem_nhds_iff.mp (hF.and he)
  refine ⟨U,ho,hy,m,hm,F,fun i z hz ↦
    (((hU hz).1 i).mdifferentiableAt (by simp)).mdifferentiableWithinAt,?_⟩
  ext z
  simp only [mem_inter_iff,mem_ofPred_eq]
  rw [and_comm]
  refine and_congr_right fun hz ↦ ?_
  rw [(hU hz).2,WithBot.add_eq_bot,or_iff_left WithBot.coe_ne_bot,poleLog_bot,squareSum_eq_zero]

end KAWA.CT
