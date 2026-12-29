module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Encoding position and second derivatives by a first-order system -/

public section
noncomputable section
namespace KAWA.Elliptic
open Set Filter
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 5

variable {n l : ℕ} {α ε lam : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "W" => EuclideanSpace ℝ (Fin l)
local notation "P" => (E →L[ℝ] W)
variable {U : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
  {Ψ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin l)) → ℝ}

local notation "D₁" => (E →L[ℝ] ℝ)
local notation "D₂" => (E →L[ℝ] D₁)
open InnerProductSpace

/-- Recover the position by Riesz representation of the last component and
the Hessian by translating the first component. In the linearized equation
the position derivative contributes one more evaluation direction. -/
theorem jet_constraint (R : W ≃L[ℝ] (D₁ × ℝ)) (c : E) (H : D₂)
    (G : E × D₂ → ℝ) (hG : ContDiff ℝ ∞ G)
    {ι : Type} [Fintype ι] (a : ι → E)
    (h : ∀ A : D₂, fderiv ℝ G (c,H) (0,A) = ∑ i, A (a i) (a i)) :
    ∃ (F : P → ℝ) (b : E), ContDiff ℝ ∞ F ∧
      (∀ A : P, fderiv ℝ F 0 A = (∑ i, (R (A (a i))).1 (a i)) + (R (A b)).2) ∧
      (∀ (A : P) (x : E) (M : D₂),
        (∀ v, R (A v) = ((M-H) v, ⟪x-c,v⟫_ℝ)) → F A = G (x,M)) := by
  let S : P →L[ℝ] D₂ := ContinuousLinearMap.compL ℝ E W D₁
    ((ContinuousLinearMap.fst ℝ D₁ ℝ).comp R.toContinuousLinearMap)
  let Y : P →L[ℝ] D₁ := ContinuousLinearMap.compL ℝ E W ℝ
    ((ContinuousLinearMap.snd ℝ D₁ ℝ).comp R.toContinuousLinearMap)
  let I : D₁ →L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let T : P →L[ℝ] E × D₂ := (I.comp Y).prod S
  let φ : P → E × D₂ := fun A ↦ (c,H) + T A
  let V : D₁ := (fderiv ℝ G (c,H)).comp (ContinuousLinearMap.inl ℝ E D₂)
  let b : E := (toDual ℝ E).symm V
  have hb (Z : D₁) : fderiv ℝ G (c,H) (I Z,0) = Z b := by
    change V ((toDual ℝ E).symm Z) = Z ((toDual ℝ E).symm V)
    rw [← toDual_symm_apply, real_inner_comm, toDual_symm_apply]
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.add T.contDiff
  refine ⟨G ∘ φ,b,hG.comp hφ,?_,?_⟩
  · intro A
    have hd : HasFDerivAt φ T 0 := T.hasFDerivAt.const_add (c,H)
    have hg : HasFDerivAt G (fderiv ℝ G (c,H)) (φ 0) := by
      simp only [φ,map_zero,add_zero]
      exact (hG.differentiable (by simp) _).hasFDerivAt
    have ht : T A = (0,S A) + (I (Y A),0) := by
      change (I (Y A),S A) = _
      simp
    rw [(hg.comp 0 hd).fderiv, ContinuousLinearMap.comp_apply, ht, map_add, h, hb]
    rfl
  intro A x M hA
  have hS : S A = M-H := by
    ext1 v
    exact congrArg Prod.fst (hA v)
  have hY : Y A = toDual ℝ E (x-c) := by
    ext1 v
    exact congrArg Prod.snd (hA v)
  have hI : I (Y A) = x-c := by
    rw [hY]
    exact (toDual ℝ E).symm_apply_apply _
  change G (c + I (Y A), H + S A) = G (x,M)
  rw [hI,hS,add_sub_cancel,add_sub_cancel]

end KAWA.Elliptic
