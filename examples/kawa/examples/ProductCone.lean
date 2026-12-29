module

public import ProductClass
public import ProductForms
import Mathlib.Tactic.FinCases

/-! # The Kähler quadrant and the independence of the factor classes in Example 3.15 -/

public section
noncomputable section
namespace KAWA.SphereProduct
local notation "S" => (OnePoint ℂ × OnePoint ℂ)
local notation "a₀" => classOf 2 S (fsPull 0)
local notation "a₁" => classOf 2 S (fsPull 1)
set_option maxHeartbeats 1000000

theorem product_cone_iff (r s : ℝ) :
    r • a₀ + s • a₁ ∈ kahlerCone 2 S ↔ 0 < r ∧ 0 < s := by
  rw [← map_smul, ← map_smul, ← map_add]
  constructor
  · exact positive_coefficients _ r s (product_metricMatrix r s)
  · exact fun h ↦ ⟨_,product_kahler h.1 h.2,rfl⟩

theorem product_class_eq_zero_iff (r s : ℝ) :
    r • a₀ + s • a₁ = 0 ↔ r = 0 ∧ s = 0 :=
  quadrant_independent _ _ product_cone_iff r s

theorem product_class_injective :
    Function.Injective (fun r : ℝ × ℝ ↦ r.1 • a₀ + r.2 • a₁) := by
  intro r s hrs
  have h : (r.1 - s.1) • a₀ + (r.2 - s.2) • a₁ = 0 := by
    rw [sub_smul,sub_smul,sub_add_sub_comm,sub_eq_zero]
    exact hrs
  have he := (product_class_eq_zero_iff _ _).mp h
  exact Prod.ext (sub_eq_zero.mp he.1) (sub_eq_zero.mp he.2)

theorem pull_linearIndependent :
    LinearIndependent ℝ (fun i : Fin 2 ↦ classOf 2 S (fsPull i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have h := (product_class_eq_zero_iff _ _).mp hg
  fin_cases i
  · exact h.1
  · exact h.2

end KAWA.SphereProduct
