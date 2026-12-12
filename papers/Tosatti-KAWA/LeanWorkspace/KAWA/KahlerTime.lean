module

public import LeanWorkspace.KAWA.Nef
import Mathlib.Tactic.Module

/-!
# The class ray and smooth positive backgrounds of §§3.1–3.2

The class c is arbitrary. These results apply to the first Chern class as soon
as it has been constructed. No existence or continuation of flows is assumed.
-/
public section
namespace KAWA
open scoped Manifold ContDiff ENNReal
variable (n : ℕ) (X : Type*) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- Supremum in (3.1), with c as the direction class. -/
@[expose] noncomputable def classTime (w : ↥(closedForms n X)) (c : H11 n X) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {t : ℝ | 0 < t ∧
    classOf n X w - (2 * Real.pi * t) • c ∈ kahlerCone n X})

theorem classTime_eq (w : ↥(closedForms n X)) (c : H11 n X) :
    classTime n X w c =
      coneTime (kahlerCone n X) (classOf n X w) ((2 * Real.pi) • (-c)) :=
  (coneTime_neg_two_pi_eq _ _ _).symm

theorem classTime_spec (w : ↥(closedForms n X)) (hw : IsKahler w) (c : H11 n X) :
    0 < classTime n X w c ∧
    (∀ t : ℝ, 0 ≤ t → (classOf n X w - (2 * Real.pi * t) • c ∈ kahlerCone n X ↔
      ENNReal.ofReal t < classTime n X w c)) ∧
    (classTime n X w c = ⊤ ↔ IsNef n X (-c)) := by
  let := moduleTopology ℝ (H11 n X)
  let := IsModuleTopology.isTopologicalAddGroup ℝ (H11 n X)
  have h := isOpen_kahlerCone n X
  have h0 : classOf n X w ∈ kahlerCone n X := ⟨w, hw, rfl⟩
  rw [classTime_eq]
  refine ⟨coneTime_pos h h0 _, ?_, coneTime_neg_two_pi_eq_top_iff h h0 c⟩
  intro t ht
  rw [← ray_mem_iff_lt_coneTime h h0 ht, smul_smul, mul_comm t, smul_neg, sub_eq_add_neg]

theorem classTime_endpoint (w : ↥(closedForms n X)) (hw : IsKahler w) (c : H11 n X)
    (hfin : classTime n X w c ≠ ⊤) :
    let a := classOf n X w - (2 * Real.pi * (classTime n X w c).toReal) • c
    IsNef n X a ∧ a ∉ kahlerCone n X := by
  let := moduleTopology ℝ (H11 n X)
  let := IsModuleTopology.isTopologicalAddGroup ℝ (H11 n X)
  have h0 : classOf n X w ∈ kahlerCone n X := ⟨w, hw, rfl⟩
  have h := isOpen_kahlerCone n X
  rw [classTime_eq] at hfin ⊢
  have he := ray_mem_frontier_of_coneTime_ne_top h h0 hfin
  rw [h.frontier_eq, smul_smul, mul_comm _ (2 * Real.pi), smul_neg, ← sub_eq_add_neg] at he
  exact he

/-- Existence of a smooth closed representative at the chosen time and
the interpolation formulas (3.2), (3.3) on the entire closed interval. -/
theorem positive_background (w : ↥(closedForms n X)) (hw : IsKahler w) (c : H11 n X)
    (T : ℝ) (hT : 0 < T) (hT' : ENNReal.ofReal T < classTime n X w c) :
    ∃ η : ↥(closedForms n X), IsKahler η ∧
      classOf n X η = classOf n X w - (2 * Real.pi * T) • c ∧
      let χ := T⁻¹ • (η - w)
      classOf n X χ = -(2 * Real.pi) • c ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, w + t • χ = T⁻¹ • ((T - t) • w + t • η) ∧
        IsKahler (w + t • χ) := by
  obtain ⟨η, hη, he⟩ := ((classTime_spec n X w hw c).2.1 T hT.le).mpr hT'
  refine ⟨η, hη, he, ?_, ?_⟩
  · rw [map_smul, sub_eq_add_neg η, ← neg_one_smul ℝ w, map_add, map_smul, neg_one_smul, ← sub_eq_add_neg, he, sub_right_comm, sub_self, zero_sub, smul_neg, smul_smul,
        mul_comm _ T, ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul, neg_smul]
  · intro t ht
    have hpos := (show IsKahler η from hη).convex hw
      (div_nonneg ht.1 hT.le) ((div_le_one hT).mpr ht.2)
    have h1 : w + t • T⁻¹ • (η - w) = (t / T) • η + (1 - t / T) • w := by
      rw [div_eq_mul_inv]
      module
    refine ⟨?_, h1.symm ▸ hpos⟩
    rw [smul_add, smul_smul T⁻¹, mul_sub, inv_mul_cancel₀ hT.ne']
    module

end KAWA
