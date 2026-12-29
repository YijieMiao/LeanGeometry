module

public import ProductCrossHol
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The mixed coefficient on the product vanishes at infinity

KAWA Example 3.15. Change only the first chart to its reciprocal. The
Jacobian entry is -1/z², so the mixed coefficient tends to zero along
every line parallel to the first axis.
-/

public section
noncomputable section
namespace KAWA.SphereProduct
open Filter Set Complex Matrix
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology
local notation "P" => OnePoint ℂ
local notation "S" => (OnePoint ℂ × OnePoint ℂ)
local notation "V" => (Fin 2 → ℂ)
local notation "U" => (Fin 1 → ℂ)
set_option maxHeartbeats 1000000

private theorem opposite (e : Chart 1 P) :
    ∃ f : Chart 1 P, (∀ z : U, z 0 ≠ 0 → e.val.symm z ∈ f.val.source) ∧
      ∀ z : U, f.val (e.val.symm z) 0 = (z 0)⁻¹ := by
  rcases Sphere.chart_cases e with rfl|rfl
  · refine ⟨Sphere.reciprocal,?_,fun _ ↦ rfl⟩
    intro z hz
    exact fun h ↦ hz (OnePoint.coe_injective h)
  · refine ⟨Sphere.finite,?_,?_⟩
    · intro z hz
      change Sphere.atInfinity (z 0) ≠ OnePoint.infty
      simp [Sphere.atInfinity,hz]
    intro z
    change (Sphere.atInfinity (z 0)).elim 0 id = (z 0)⁻¹
    by_cases h : z 0 = 0 <;> simp [Sphere.atInfinity,h]

theorem switch_first (e : Chart 2 S) :
    ∃ f : Chart 2 S, (∀ z : V, z 0 ≠ 0 → e.val.symm z ∈ f.val.source) ∧
      f.val ∘ e.val.symm = fun z ↦ ![(z 0)⁻¹,z 1] := by
  obtain ⟨a,hs,ha⟩ := opposite (side e 0)
  let d : Fin 2 → Chart 1 P := ![a,side e 1]
  refine ⟨⟨productChart d,d,rfl⟩,?_,?_⟩
  · intro z hz
    rw [← productChart_side e]
    exact ⟨hs (coord 0 z) hz,(side e 1).val.map_target
      (show coord 1 z ∈ (side e 1).val.target by rw [Sphere.target_eq]; trivial)⟩
  · funext z i
    rw [← productChart_side e]
    fin_cases i
    · exact ha (coord 0 z)
    · exact congrFun ((side e 1).val.right_inv
        (show coord 1 z ∈ (side e 1).val.target by rw [Sphere.target_eq]; trivial)) 0

theorem cross_inversion (a : ↥(closedForms 2 S)) (e : Chart 2 S) :
    ∃ f : Chart 2 S, ∀ x y : ℂ, x ≠ 0 →
      metricMatrix a e ![x,y] 1 0 = metricMatrix a f ![x⁻¹,y] 1 0 * (-(x^2)⁻¹) := by
  obtain ⟨f,hs,hf⟩ := switch_first e
  refine ⟨f,?_⟩
  intro x y hx
  let z := ![x,y]
  have hz : z ∈ e.val.target := by rw [target_eq]; exact mem_univ _
  have hm := hs z hx
  have hd := (transition_smooth e f z hm).differentiableAt (by simp)
  let J := LinearMap.toMatrix' (fderiv ℂ (f.val ∘ e.val.symm) z).toLinearMap
  have hJ₀ (i : Fin 2) : J 0 i = -(x ^ 2)⁻¹ * (Pi.single i 1 : V) 0 := by
    have h₀ : (fun w ↦ (f.val ∘ e.val.symm) w 0) = (fun y : ℂ ↦ y⁻¹) ∘ (fun w : V ↦ w 0) := by
      rw [hf]
      rfl
    have d := fderiv_apply hd 0
    rw [h₀,((hasDerivAt_inv hx).comp_hasFDerivAt_of_eq z (hasFDerivAt_apply (𝕜 := ℂ) 0 z)
      rfl).fderiv] at d
    rw [show J 0 i = fderiv ℂ (f.val ∘ e.val.symm) z (Pi.single i 1) 0 from
      LinearMap.toMatrix'_apply _ _ _]
    exact congrArg (fun L : V →L[ℂ] ℂ ↦ L (Pi.single i 1)) d.symm
  have hJ₁ (i : Fin 2) : J 1 i = (Pi.single i 1 : V) 1 := by
    have h₁ : (fun w ↦ (f.val ∘ e.val.symm) w 1) = (fun w : V ↦ w 1) := by
      rw [hf]
      rfl
    have d := fderiv_apply hd 1
    rw [h₁,(hasFDerivAt_apply (𝕜 := ℂ) 1 z).fderiv] at d
    rw [show J 1 i = fderiv ℂ (f.val ∘ e.val.symm) z (Pi.single i 1) 1 from
      LinearMap.toMatrix'_apply _ _ _]
    exact congrArg (fun L : V →L[ℂ] ℂ ↦ L (Pi.single i 1)) d.symm
  have he : metricMatrix a e z = Jᴴ * metricMatrix a f ![x⁻¹,y] * J := by
    rw [metricMatrix_change a e f hz hm, show f.val (e.val.symm z) = ![x⁻¹,y] from congrFun hf z]
  rw [he]
  simp [Matrix.mul_apply,Fin.sum_univ_two,hJ₀,hJ₁]

end KAWA.SphereProduct
