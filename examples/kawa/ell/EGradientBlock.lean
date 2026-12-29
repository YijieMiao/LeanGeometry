module

public import ENullForm

/-! # A symmetric quadratic correction for a block of gradient components -/

public section
noncomputable section
namespace KAWA.Elliptic
open Set Filter MeasureTheory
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

-- Apply the scalar first-derivative identity after projecting onto the two
-- components. The test projection has support inside the original support.
private theorem projected_swap (ho : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (ζ : E → W) (hz : ContDiff ℝ 1 ζ) (hc : HasCompactSupport ζ) (hs : tsupport ζ ⊆ U)
    (L M : W →L[ℝ] ℝ) (a b : E) :
    (∫ x in U, L (fderiv ℝ u x a) * M (fderiv ℝ ζ x b)) =
      ∫ x in U, L (fderiv ℝ u x b) * M (fderiv ℝ ζ x a) := by
  have hsub : tsupport (M ∘ ζ) ⊆ tsupport ζ := by
    refine closure_mono fun x h ↦ ?_
    exact fun he ↦ h (by rw [Function.comp_apply, he, map_zero])
  have hi (v w : E) :
      (∫ x in U, L (fderiv ℝ u x v) * M (fderiv ℝ ζ x w)) =
        ∫ x in U, fderiv ℝ (L ∘ u) x v * fderiv ℝ (M ∘ ζ) x w := by
    refine setIntegral_congr_fun ho.measurableSet fun x hx ↦ ?_
    have hdu := (hu.contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero
    have hdz := hz.differentiable one_ne_zero x
    rw [(L.hasFDerivAt.comp x hdu.hasFDerivAt).fderiv,
      (M.hasFDerivAt.comp x hdz.hasFDerivAt).fderiv]
    rfl
  rw [hi a b, hi b a]
  exact integral_fderiv_mul_swap ho (L.contDiff.comp_contDiffOn hu) (M.contDiff.comp hz)
    (hc.isCompact.of_isClosed_subset (isClosed_tsupport _) hsub) (hsub.trans hs) a b

private theorem projected_integrable (ho : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (ζ : E → W) (hz : ContDiff ℝ 1 ζ) (hc : HasCompactSupport ζ) (hs : tsupport ζ ⊆ U)
    (L M : W →L[ℝ] ℝ) (a b : E) :
    IntegrableOn (fun x ↦ L (fderiv ℝ u x a) * M (fderiv ℝ ζ x b)) U volume := by
  apply Integrable.integrableOn
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport ζ) ?_).mp
  · refine ContinuousOn.integrableOn_compact hc.isCompact ?_
    have hu' := (hu.continuousOn_fderiv_of_isOpen ho (by simp)).mono hs
    have hz' := (hz.continuous_fderiv one_ne_zero).continuousOn (s := tsupport ζ)
    exact (L.continuous.comp_continuousOn (hu'.clm_apply (continuousOn_const (c := a)))).mul
      (M.continuous.comp_continuousOn (hz'.clm_apply (continuousOn_const (c := b))))
  intro x hx
  by_contra h
  exact hx (by simp only [fderiv_of_notMem_tsupport ℝ h, zero_apply, map_zero, mul_zero])

/-- The squared norm of a block minus its squared trace defines a symmetric
bilinear form by polarization. When the block of the derivative is symmetric,
the associated first variation vanishes against every compactly supported test. -/
theorem gradient_block (ho : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    {ι : Type} [Fintype ι] (a : ι → E) (L : ι → W →L[ℝ] ℝ)
    (hs : ∀ x ∈ U, ∀ i j, L i (fderiv ℝ u x (a j)) = L j (fderiv ℝ u x (a i))) :
    ∃ B : P →L[ℝ] P →L[ℝ] ℝ, (∀ A C, B A C = B C A) ∧
      (∀ A, B A A = (∑ i, ∑ j, (L i (A (a j)))^2) - (∑ i, L i (A (a i)))^2) ∧
      ∀ ζ : E → W, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U →
        (∫ x in U, B (fderiv ℝ u x) (fderiv ℝ ζ x)) = 0 := by
  let D (i j : ι) : P →L[ℝ] ℝ := (L i).comp (ContinuousLinearMap.apply ℝ W (a j))
  let B : P →L[ℝ] P →L[ℝ] ℝ :=
    ∑ i, ∑ j, ((D i j).smulRight (D i j) - (D j j).smulRight (D i i))
  have hB (A C : P) : B A C = ∑ i, ∑ j,
      (L i (A (a j)) * L i (C (a j)) - L j (A (a j)) * L i (C (a i))) := by
    simp only [B, _root_.sum_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul]
    rfl
  have hform (A C : P) : B A C = (∑ i, ∑ j, L i (A (a j)) * L i (C (a j))) -
      (∑ j, L j (A (a j))) * (∑ i, L i (C (a i))) := by
    rw [hB]
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  refine ⟨B, ?_, ?_, ?_⟩
  · intro A C
    rw [hform, hform]
    simp only [mul_comm]
  · intro A
    simp only [hform, sq]
  intro ζ hz hc ht
  let H (i j : ι) (x : E) :=
    L i (fderiv ℝ u x (a j)) * L i (fderiv ℝ ζ x (a j)) -
      L j (fderiv ℝ u x (a j)) * L i (fderiv ℝ ζ x (a i))
  have hI := projected_integrable ho hu ζ hz hc ht
  have hH (i j : ι) : IntegrableOn (H i j) U volume :=
    (hI (L i) (L i) (a j) (a j)).sub (hI (L j) (L i) (a j) (a i))
  have hzero (i j : ι) : (∫ x in U, H i j x) = 0 := by
    unfold H
    rw [integral_sub (hI (L i) (L i) (a j) (a j)) (hI (L j) (L i) (a j) (a i)),
      sub_eq_zero, ← projected_swap ho hu ζ hz hc ht (L j) (L i) (a i) (a j)]
    refine setIntegral_congr_fun ho.measurableSet fun x hx ↦ ?_
    rw [hs x hx i j]
  simp only [hB]
  change (∫ x in U, ∑ i, ∑ j, H i j x) = 0
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hH i j))]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ hH i j)]
  exact Finset.sum_eq_zero fun j _ ↦ hzero i j

end KAWA.Elliptic
