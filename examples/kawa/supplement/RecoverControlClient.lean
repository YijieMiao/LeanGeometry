module

public import RecoverControl
import Mathlib.Util.AssertNoSorry

/-!
# Independent tests for the scalar value and divided difference estimates
-/

namespace KAWA.RecoverControlClient
open Set Filter
open scoped ContDiff Topology NNReal
open DifferentialGeometry.Analysis.Schauder
open KAWA.Cutoff KAWA.LocalShift

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {χ : V → ℝ}
local notation "J" => ((V →L[ℝ] ℝ) × (V →L[ℝ] (V →L[ℝ] ℝ)))

assert_no_sorry KAWA.LocalShift.exists_recover_control
#print axioms KAWA.LocalShift.exists_recover_control

example (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ U ∈ 𝓝 (0 : V), IsOpen U ∧
      (∀ a ∈ U, ∀ y, 1 / 2 < 1 + fderiv ℝ χ y a) ∧
      (∀ a ∈ U, ∀ y : V, ∀ w : J, ∀ l : J →L[ℝ] ℝ,
        ContDiffAt ℝ ∞ (fun b => l (recover χ b y w)) a) ∧
      ∀ (x : V) (r : ℝ≥0) (k : ℕ), ∃ M : ℝ, 0 ≤ M ∧
        ∀ β : ℝ≥0, β ≤ 1 → ∀ {D : ℝ≥0} {W : ParabolicPoint V → J},
        Controlled β D (cylinder x r 1) W → ∀ (l : J →L[ℝ] ℝ) (a : V), a ∈ U →
        ∀ p q : ↥(cylinder x r 1),
          let f := fun b (z : ↥(cylinder x r 1)) => l (recover χ b z.val.space (W z.val))
          ‖iteratedFDeriv ℝ k (fun b => f b p) a‖ ≤ M * ‖l‖ * D ∧
          ‖iteratedFDeriv ℝ k (fun b => (f b p - f b q) / dist p q ^ (β : ℝ)) a‖ ≤
            M * ‖l‖ * D :=
  exists_recover_control hs hc

variable {x : V} {r C α : ℝ≥0}
local notation "Q" => (cylinder x r 1)

-- The two suprema are controlled separately, including the diagonal.
example (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (ha : α ≤ 1)
    {W : ParabolicPoint V → J} (hw : Controlled α C (cylinder x r 1) W)
    (l : J →L[ℝ] ℝ) :
    let F := fun b (p : Q) => l (recover χ b p.val.space (W p.val))
    ∃ U ∈ 𝓝 (0 : V), IsOpen U ∧
      (∀ a ∈ U, ∀ p, ContDiffAt ℝ ∞ (fun b => F b p) a) ∧
      (∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ U,
        (∀ p, ‖iteratedFDeriv ℝ k (fun b => F b p) a‖ ≤ B) ∧
        ∀ q : ↥Q × ↥Q, ‖iteratedFDeriv ℝ k
          (fun b => (F b q.1 - F b q.2) / dist q.1 q.2 ^ (α : ℝ)) a‖ ≤ B) := by
  intro F
  obtain ⟨U,hU,ho,_,hd,hM⟩ := exists_recover_control hs hc
  refine ⟨U,hU,ho,fun a h p => hd a h _ _ l,?_⟩
  intro k
  obtain ⟨M,hM,h⟩ := hM x r k
  refine ⟨M * ‖l‖ * C,by positivity,?_⟩
  intro a h'
  have ht := h α ha hw l a h'
  exact ⟨fun p => (ht p p).1,fun q => (ht q.1 q.2).2⟩

end KAWA.RecoverControlClient
