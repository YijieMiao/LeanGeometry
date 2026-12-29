module

public import DifferentialGeometry.Analysis.Schauder.Elliptic.LegendreSystemHigherRegularity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # A quadratic energy for the known coordinate components of a gradient

Each direction contributes a constant forcing equal to its squared norm
times the Riesz vector of the selected component. The family need not be
orthogonal or span the domain. -/

public section
noncomputable section
namespace KAWA.Elliptic
open Set Filter MeasureTheory DifferentialGeometry.Analysis.Schauder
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

open InnerProductSpace

private theorem coordinate_direction (c a : E) (T : W →L[ℝ] ℝ) (ζ : E → W)
    (hz : ContDiff ℝ 1 ζ) (hc : HasCompactSupport ζ) :
    Integrable (fun x ↦ ⟪x-c,a⟫_ℝ * T (fderiv ℝ ζ x a)) volume ∧
      (∫ x, ⟪x-c,a⟫_ℝ * T (fderiv ℝ ζ x a)) = -(⟪a,a⟫_ℝ * ∫ x, T (ζ x)) := by
  let f (x : E) := ⟪x-c,a⟫_ℝ
  let r := T ∘ ζ
  have hf (x : E) : HasFDerivAt f (toDual ℝ E a) x := by
    have h := (toDual ℝ E a).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
    have he : f = (toDual ℝ E a) ∘ (fun x ↦ x - c) := funext fun x ↦ real_inner_comm a (x-c)
    rw [he]
    exact h
  have hr : ContDiff ℝ 1 r := T.contDiff.comp hz
  have hr' : HasCompactSupport r :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_comp_subset (map_zero T) ζ)
  have hd (x : E) : fderiv ℝ r x a = T (fderiv ℝ ζ x a) := by
    rw [show fderiv ℝ r x = T.comp (fderiv ℝ ζ x) from
      (T.hasFDerivAt.comp x ((hz.differentiable one_ne_zero) x).hasFDerivAt).fderiv]
    rfl
  have hc' : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt
  have h₁ : Integrable (fun x ↦ fderiv ℝ f x a * r x) volume := by
    simp_rw [fun x ↦ (hf x).fderiv]
    exact (hr.continuous.integrable_of_hasCompactSupport hr').const_mul _
  have h₂ : Integrable (fun x ↦ f x * fderiv ℝ r x a) volume :=
    Continuous.integrable_of_hasCompactSupport
      (hc'.mul ((hr.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := a))))
      (hr'.fderiv_apply ℝ a).mul_left
  have h₃ : Integrable (fun x ↦ f x * r x) volume :=
    (hc'.mul hr.continuous).integrable_of_hasCompactSupport hr'.mul_left
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h₃
    (fun x _ ↦ (hf x).differentiableAt) (fun x _ ↦ (hr.differentiable one_ne_zero) x)
  simp_rw [hd,fun x ↦ (hf x).fderiv, integral_const_mul] at h
  simp_rw [hd] at h₂
  exact ⟨h₂,h⟩

/-- A prescribed coordinate component of the derivative contributes a
symmetric quadratic form to the energy and a constant vector to its
Euler–Lagrange equation. -/
theorem coordinate_block (ho : IsOpen U) (_hu : ContDiffOn ℝ 1 u U)
    {ι : Type} [Fintype ι] (a : ι → E) (T : W →L[ℝ] ℝ) (c : E)
    (hs : ∀ x ∈ U, ∀ y, T (fderiv ℝ u x y) = ⟪x-c,y⟫_ℝ) :
    ∃ (B : P →L[ℝ] P →L[ℝ] ℝ) (g : W), (∀ A C, B A C = B C A) ∧
      (∀ A, B A A = ∑ i, (T (A (a i))) ^ 2) ∧
      ∀ ζ : E → W, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U →
        (∫ x in U, B (fderiv ℝ u x) (fderiv ℝ ζ x)) = -(∫ x in U, ⟪ζ x,g⟫_ℝ) := by
  let L (i : ι) := T.comp (ContinuousLinearMap.apply ℝ W (a i))
  let B : P →L[ℝ] P →L[ℝ] ℝ := ∑ i, (L i).smulRight (L i)
  let g : W := (∑ i, ⟪a i,a i⟫_ℝ) • (toDual ℝ W).symm T
  have hB (A C : P) : B A C = ∑ i, T (A (a i)) * T (C (a i)) := by
    simp only [B, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    rfl
  refine ⟨B,g,fun A C ↦ ?_,fun A ↦ ?_,fun ζ hz hc hζ ↦ ?_⟩
  · rw [hB,hB]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · simp_rw [hB,sq]
  have hi (i : ι) := coordinate_direction c (a i) T ζ hz hc
  have hg (x : E) : ⟪ζ x, g⟫_ℝ = (∑ i, ⟪a i,a i⟫_ℝ) * T (ζ x) := by
    unfold g
    rw [real_inner_smul_right, real_inner_comm, toDual_symm_apply]
  have he : (∫ x in U, B (fderiv ℝ u x) (fderiv ℝ ζ x)) =
      ∫ x, ∑ i, ⟪x-c,a i⟫_ℝ * T (fderiv ℝ ζ x (a i)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
        (f := fun x ↦ ∑ i, ⟪x-c,a i⟫_ℝ * T (fderiv ℝ ζ x (a i))) ?_]
    · apply setIntegral_congr_fun ho.measurableSet
      intro x hx
      simp only [hB,hs x hx]
    · intro x hx
      simp only [fderiv_of_notMem_tsupport ℝ (mt (@hζ x) hx), _root_.zero_apply,
        map_zero, mul_zero, Finset.sum_const_zero]
  rw [he,integral_finsetSum _ (fun i _ ↦ (hi i).1),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      (f := fun x ↦ ⟪ζ x,g⟫_ℝ) (fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (mt (@hζ x) hx),inner_zero_left])]
  simp_rw [fun i ↦ (hi i).2, hg, integral_const_mul, Finset.sum_neg_distrib, Finset.sum_mul]

end KAWA.Elliptic
