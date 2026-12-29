module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # The linear time lift and its two endpoint traces -/

namespace KAWA.Elliptic
open Set
open scoped Manifold ContDiff

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1800000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {α : ℝ}

local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
local notation "J" => Icc (0 : ℝ) 1
local notation "D" => (potentialDomain s e K U α)
local notation "T" => (potentialTime (s := s) (e := e) (K := K) (U := U) (α := α))

example (u : FunR) (v : ↥D)
    (hv : ∀ (x : X) (t : ↥J), v.val.1 (x,t) = t.val * u x) :
    ∀ (x : X) (t : ↥J), (T v).val.1 (x,t) = u x :=
  potentialTime_eq_of_time_mul u v hv

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < α) (hl : α < 1)

include hU hK hc ha hl in
example (u : FunR) :
    ∃ v : ↥D, ∀ (x : X) (t : ↥J), v.val.1 (x,t) = t.val * u x :=
  exists_time_mul hU hK hc ha hl u

include hU hK hc ha hl in
example (u : FunR) :
    ∃ v : ↥D, (∀ (x : X) (t : ↥J), v.val.1 (x,t) = t.val * u x) ∧
      (∀ (x : X) (t : ↥J), (T v).val.1 (x,t) = u x) ∧
      ∀ x : X, v.val.1 (x,⟨1,right_mem_Icc.mpr zero_le_one⟩) = u x ∧
        (T v).val.1 (x,⟨0,left_mem_Icc.mpr zero_le_one⟩) = u x := by
  refine (exists_time_mul hU hK hc ha hl u).elim fun v hv ↦ ?_
  have ht := potentialTime_eq_of_time_mul u v hv
  refine ⟨v,hv,ht,fun x ↦ ⟨?_,ht x _⟩⟩
  rw [hv]
  exact one_mul (u x)

assert_no_sorry KAWA.Elliptic.exists_time_mul
assert_no_sorry KAWA.Elliptic.potentialTime_eq_of_time_mul
#print axioms KAWA.Elliptic.exists_time_mul
#print axioms KAWA.Elliptic.potentialTime_eq_of_time_mul

end KAWA.Elliptic
