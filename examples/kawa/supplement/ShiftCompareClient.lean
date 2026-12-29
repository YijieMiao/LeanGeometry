module

import ShiftCompare
import Mathlib.Util.AssertNoSorry

/-!
# Applying comparison at the center of a localized translation
-/

namespace KAWA
open Set Filter Matrix
open scoped Topology ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxSynthPendingDepth 3

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [CompactSpace X]
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
variable {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {α : ℝ}
local notation "G" => (potentialDomain s e K U α)

assert_no_sorry potentialValue_eq_of_pullback
#print axioms potentialValue_eq_of_pullback

example (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (u v : ↥G) (φ : X ≃ₜ X)
    (he : ∀ t, ∀ ht : t ∈ Ioo (0 : ℝ) 1, ∀ y : X, ∃ (i : ↥s) (A : M),
      let z := (e i).val y
      let w := fun x ↦ potentialValue v (φ.symm x,t)
      let B := A + chartLevi w (e i) z
      let C := A + chartLevi (fun x ↦ potentialValue u (x,t)) (e i) z
      y ∈ (e i).val.source ∧ z ∈ K i ∧ ContDiffAt ℝ 2 (w ∘ (e i).val.symm) z ∧
        A.PosDef ∧ B.PosDef ∧ C.PosDef ∧
        v.val.2.1.val.1 (φ.symm y,⟨t,Ioo_subset_Icc_self ht⟩) -
          Real.log (B.det.re / A.det.re) =
        u.val.2.1.val.1 (y,⟨t,Ioo_subset_Icc_self ht⟩) -
          Real.log (C.det.re / A.det.re))
    (x : X) {t : ℝ} (ht : t ∈ Ico 0 1) :
    potentialValue v (x,t) = potentialValue u (φ x,t) :=
  potentialValue_eq_of_pullback ho hk u v φ he x ht

example (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (u : ↥G) (b : V → ↥G) (φ : V → X ≃ₜ X) (c : Chart n X) (x : V)
    (hφ : ∀ᶠ a in 𝓝 0, φ a (c.val.symm x) = c.val.symm (x+a))
    (he : ∀ᶠ a in 𝓝 0, ∀ t, ∀ ht : t ∈ Ioo (0 : ℝ) 1, ∀ y : X, ∃ (i : ↥s) (A : M),
      let z := (e i).val y
      let w := fun x ↦ potentialValue (b a) ((φ a).symm x,t)
      let B := A + chartLevi w (e i) z
      let C := A + chartLevi (fun x ↦ potentialValue u (x,t)) (e i) z
      y ∈ (e i).val.source ∧ z ∈ K i ∧ ContDiffAt ℝ 2 (w ∘ (e i).val.symm) z ∧
        A.PosDef ∧ B.PosDef ∧ C.PosDef ∧
        (b a).val.2.1.val.1 ((φ a).symm y,⟨t,Ioo_subset_Icc_self ht⟩) -
          Real.log (B.det.re / A.det.re) =
        u.val.2.1.val.1 (y,⟨t,Ioo_subset_Icc_self ht⟩) -
          Real.log (C.det.re / A.det.re))
    {T : ℝ} (hT : T < 1) :
    ∀ᶠ a in 𝓝 0, ∀ t : ↥(Icc (0 : ℝ) T),
      potentialValue (b a) (c.val.symm x,t.val) =
        potentialValue u (c.val.symm (x+a),t.val) := by
  filter_upwards [hφ,he] with a ha hr
  intro t
  have ht : t.val ∈ Ico (0 : ℝ) 1 := ⟨t.property.1,t.property.2.trans_lt hT⟩
  exact (potentialValue_eq_of_pullback ho hk u (b a) (φ a) hr (c.val.symm x) ht).trans
    (congrArg (fun y ↦ potentialValue u (y,t.val)) ha)

end KAWA
