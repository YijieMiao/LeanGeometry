module

public import LeanWorkspace.KAWA.Bisectional
public import LeanWorkspace.KAWA.CurvatureChange
import Mathlib.Tactic.Ring

/-! # Bisectional curvature is invariant under a change of holomorphic chart -/

public section
namespace KAWA
open Matrix
open scoped Kronecker
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "M(" m ")" => Matrix (Fin m) (Fin m) ℂ
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ}

open scoped ComplexOrder MatrixOrder
variable {χ : ↥(closedForms n X)} {ε S : ℝ} {u : X → ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯

private theorem pure_kronecker (A : M(n)) (ξ η : V(n)) :
    (A ⊗ₖ A) *ᵥ (fun p ↦ ξ p.1 * η p.2) =
      fun p ↦ (A *ᵥ ξ) p.1 * (A *ᵥ η) p.2 := by
  funext p
  rcases p with ⟨p,q⟩
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem bisectionalCurvature_change (hw : IsKahler b) (e f : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) (ξ η : V(n)) :
    let F := f.val ∘ e.val.symm
    bisectionalCurvature b e z ξ η =
      bisectionalCurvature b f (F z) (fderiv ℂ F z ξ) (fderiv ℂ F z η) := by
  intro F
  let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
  have he (v : V(n)) : J *ᵥ v = fderiv ℂ F z v := LinearMap.toMatrix'_mulVec _ v
  have h : curvatureComponents b e z =
      (J ⊗ₖ J)ᴴ * curvatureComponents b f (F z) * (J ⊗ₖ J) :=
    curvatureComponents_change hw e f hz hx
  unfold bisectionalCurvature
  dsimp only
  rw [h,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← star_mulVec,pure_kronecker,he,he]

end KAWA
