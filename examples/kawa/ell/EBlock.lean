module

public import EConstraint

/-! # Coercivity for the trace symbol with an extra coordinate row -/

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

variable {ι : Type} [Fintype ι]

/-- The symmetric correction and the extra row restore positivity for
every nonzero real matrix, including nonsymmetric variations. -/
theorem block_positive (a : ι → E) (L : ι → W →L[ℝ] ℝ) (T : W →L[ℝ] ℝ)
    (sep : ∀ A : P, (∀ i j, L i (A (a j)) = 0) → (∀ i, T (A (a i)) = 0) → A = 0)
    (b : E) (A : P) (hne : A ≠ 0) :
    0 < ((∑ i, L i (A (a i))) + T (A b))^2 +
      ((1 / 2 : ℝ) * ((∑ i, ∑ j, (L i (A (a j)))^2) - (∑ i, L i (A (a i)))^2) +
      ((T (A b))^2 + ∑ i, (T (A (a i)))^2)) := by
  let p := ∑ i, ∑ j, (L i (A (a j)))^2
  let q := ∑ i, (T (A (a i)))^2
  have hp : 0 ≤ p := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h : 0 < p + q := by
    by_contra! hh
    have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    apply hne
    apply sep A
    · intro i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (L i (A (a j))))).mp
        hp0 i (Finset.mem_univ _)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ sq_nonneg (L i (A (a j))))).mp hi j (Finset.mem_univ _)
      exact sq_eq_zero_iff.mp hj
    · intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ sq_nonneg (T (A (a i))))).mp hq0 i (Finset.mem_univ _)
      exact sq_eq_zero_iff.mp hi
  let z := ∑ i, L i (A (a i))
  change 0 < (z + T (A b))^2 + (1/2*(p-z^2) + ((T (A b))^2 + q))
  linarith only [h,hq,sq_nonneg (z + 2*T (A b))]

private theorem pair_integrable (ho : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (B : P →L[ℝ] P →L[ℝ] ℝ) (ζ : E → W) (hz : ContDiff ℝ 1 ζ)
    (hc : HasCompactSupport ζ) (hs : tsupport ζ ⊆ U) :
    IntegrableOn (fun x ↦ B (fderiv ℝ u x) (fderiv ℝ ζ x)) U volume := by
  apply Integrable.integrableOn
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport ζ) ?_).mp
  · exact (((B.continuous.comp_continuousOn
      ((hu.continuousOn_fderiv_of_isOpen ho le_rfl).mono hs))).clm_apply
      (hz.continuous_fderiv one_ne_zero).continuousOn).integrableOn_compact hc
  intro x hx
  by_contra h
  exact hx (by simp only [fderiv_of_notMem_tsupport ℝ h, map_zero])

theorem add_weak_corrections (ho : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (B D : P →L[ℝ] P →L[ℝ] ℝ) (g : W)
    (hB : ∀ ζ : E → W, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U →
      (∫ y in U, B (fderiv ℝ u y) (fderiv ℝ ζ y)) = 0)
    (hD : ∀ ζ : E → W, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U →
      (∫ y in U, D (fderiv ℝ u y) (fderiv ℝ ζ y)) = -(∫ y in U, ⟪ζ y,g⟫_ℝ)) :
    ∀ ζ : E → W, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U →
      (∫ y in U, ((1/2:ℝ) • B + D) (fderiv ℝ u y) (fderiv ℝ ζ y)) =
        -(∫ y in U, ⟪ζ y,g⟫_ℝ) := by
  intro ζ hz hc hs
  simp only [add_apply,smul_apply,smul_eq_mul]
  rw [integral_add ((pair_integrable ho hu B ζ hz hc hs).const_mul (1/2))
        (pair_integrable ho hu D ζ hz hc hs),integral_const_mul,hB ζ hz hc hs, mul_zero,zero_add]
  exact hD ζ hz hc hs

end KAWA.Elliptic
