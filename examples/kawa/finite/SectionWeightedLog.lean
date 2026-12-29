module

public import SectionLogPole
public import LeanGeometry.Analysis.PDE.SingularNormalization

/-! # The extended logarithm of the exceptional pole -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter IsManifold Matrix
open scoped ContDiff Manifold Topology ENNReal
local notation "V" => (Fin 2 → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ,V), Surface; 𝓘(ℝ,ℝ), ℝ⟯
variable {s : ℝ}
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

/-- This is the potential with the actual value minus infinity at a zero. -/
@[expose] def poleLog (s : ℝ) (x : Surface) : WithBot ℝ :=
  if poleWeight s x = 0 then ⊥ else ↑(Real.log (poleWeight s x))

theorem singularExp_poleLog (hs : 0 < s) (x : Surface) :
    singularExp (poleLog s x) = poleWeight s x := by
  rcases (poleWeight_bounds hs x).1.eq_or_lt with h|h
  · rw [poleLog,ite_eq_left h.symm,singularExp_bot,h]
  rw [poleLog,ite_eq_right h.ne',singularExp_coe,Real.exp_log h]

theorem poleLog_usc (hs : 0 < s) : UpperSemicontinuous (poleLog s) :=
  ((continuous_singularExp_iff _).mp ((poleWeight_continuous hs).congr
    fun x ↦ (singularExp_poleLog hs x).symm)).1

theorem poleLog_nonpos (hs : 0 < s) (x : Surface) : poleLog s x ≤ 0 := by
  rw [← singularExp_le_one_iff,singularExp_poleLog hs]
  exact (poleWeight_bounds hs x).2

theorem poleLog_bot_iff (hs : 0 < s) (x : Surface) :
    poleLog s x = ⊥ ↔ x ∈ range exceptional := by
  apply not_iff_not.mp
  change poleLog s x ≠ ⊥ ↔ x ∉ range exceptional
  rw [← singularExp_pos_iff,singularExp_poleLog hs,poleWeight_pos_iff hs]

theorem poleLog_eq (hs : 0 < s) {x : Surface} (hx : x ∉ range exceptional) :
    poleLog s x = ↑(Real.log (poleWeight s x)) :=
  ite_eq_right ((poleWeight_pos_iff hs _).mpr hx).ne'

/-- Each finite point has a neighborhood on which the fixed real-valued
logarithm gives a smooth representative of the extended function. -/
theorem poleLog_smooth_off (hs : 0 < s) {x : Surface} (hx : x ∉ range exceptional) :
    ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (Real.log ∘ poleWeight s) x ∧
    ∀ᶠ y in 𝓝 x, poleLog s y = ↑(Real.log (poleWeight s y)) :=
  ⟨poleWeight_regular hs x ((poleWeight_pos_iff hs _).mpr hx),
    (embedding_exceptional.isClosed_range.isOpen_compl.eventually_mem hx).mono
      fun _ h ↦ poleLog_eq hs h⟩

theorem poleLog_unbot (s : ℝ) :
    (fun x ↦ (poleLog s x).unbotD 0) = Real.log ∘ poleWeight s := by
  funext x
  by_cases h : poleWeight s x = 0
  · simp [poleLog,h]
  simp [poleLog,h]

theorem poleLog_regular (hs : 0 < s) (x : Surface) (hx : poleLog s x ≠ ⊥) :
    ContinuousAt (poleLog s) x ∧
    ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (fun y ↦ (poleLog s y).unbotD 0) x := by
  obtain ⟨hd,he⟩ := poleLog_smooth_off hs (mt (poleLog_bot_iff hs _).mpr hx)
  rw [poleLog_unbot]
  exact ⟨(WithBot.continuous_coe.continuousAt.comp hd.continuousAt).congr_of_eventuallyEq he,hd⟩

end KAWA.Ruled
