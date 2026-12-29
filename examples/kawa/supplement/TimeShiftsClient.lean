module

import TimeShifts
import Mathlib.Util.AssertNoSorry

/-! Check translations at both endpoints and the common joining time. -/

open Set KAWA
open scoped BoundedContinuousFunction

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1500000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {α : ℝ}

local notation "J" => Icc (0 : ℝ) 1
local notation "D" => (potentialDomain s e K U α)
local notation "G" => (chartForcing s e K α)

example (ha : 0 < α) (b : ↥J) (f : ↥G) :
    ∃ g : ↥G, ∀ x (t : ↥J), g.val.1 (x,t) =
      f.val.1 (x, projIcc 0 1 zero_le_one (t.val + b.val)) :=
  forcing_left_shift ha b f

example (ha : 0 < α) (b : ↥J) (u : ↥D)
    (hi : ∀ x, u.val.2.1.val.1 (x, (⟨0,by simp⟩ : ↥J)) = 0) :
    ∃ w : ↥D, ∀ x (t : ↥J), w.val.1 (x,t) =
      u.val.1 (x, projIcc 0 1 zero_le_one (t.val - b.val)) ∧
      w.val.2.1.val.1 (x,t) =
        u.val.2.1.val.1 (x, projIcc 0 1 zero_le_one (t.val - b.val)) :=
  potential_right_shift ha b u hi

example (ha : 0 < α) (b : ↥J) (u : ↥D)
    (hi : ∀ x, u.val.2.1.val.1 (x, (⟨0,by simp⟩ : ↥J)) = 0) :
    ∃ w : ↥D, ∀ x (t : ↥J), t.val ≤ b.val →
      w.val.1 (x,t) = 0 ∧ w.val.2.1.val.1 (x,t) = 0 := by
  obtain ⟨w, hw⟩ := potential_right_shift ha b u hi
  refine ⟨w, ?_⟩
  intro x t ht
  have e : projIcc 0 1 zero_le_one (t.val - b.val) = (⟨0, by simp⟩ : ↥J) :=
    projIcc_of_le_left _ (sub_nonpos.mpr ht)
  have e' : projIcc 0 1 zero_le_one (t.val - b.val) = projIcc 0 1 zero_le_one 0 :=
    e.trans (projIcc_of_le_left zero_le_one le_rfl).symm
  exact ⟨(hw x t).1.trans ((congrArg (fun y : ↥J => u.val.1 (x,y)) e').trans
    (u.property.1 x).1), (hw x t).2.trans
      ((congrArg (fun y : ↥J => u.val.2.1.val.1 (x,y)) e).trans (hi x))⟩

assert_no_sorry KAWA.forcing_left_shift
#print axioms KAWA.forcing_left_shift
assert_no_sorry KAWA.potential_right_shift
#print axioms KAWA.potential_right_shift
