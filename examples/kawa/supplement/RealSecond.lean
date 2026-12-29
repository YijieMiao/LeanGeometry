module

public import OpenRealCompact
public import WeightedSource
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Real derivatives through order two from a Euclidean Hessian

A coordinate conversion for Tosatti, KAWA, Theorem 3.11, p. 23. The
comparison constant depends on the background form and the compact chart
piece. Both intrinsic tensor conventions are included in intrinsicSize.
-/

public section
noncomputable section
namespace KAWA.OpenDomain
open Matrix Complex Set RealChart KAWA.Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder NNReal ENNReal

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1400000

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem real_jet_transfer (L : E ≃L[ℝ] F) (g : F → G) (x : E) (j : ℕ) :
    ‖iteratedFDeriv ℝ j g (L x)‖ ≤
      ‖iteratedFDeriv ℝ j (g ∘ L) x‖ * ‖L.symm.toContinuousLinearMap‖ ^ j := by
  have he := L.symm.iteratedFDerivWithin_comp_right (g ∘ L) uniqueDiffOn_univ
    (mem_univ (L.symm (L x))) j
  have eq : (g ∘ L) ∘ L.symm = g := by ext; simp
  simp only [preimage_univ, iteratedFDerivWithin_univ,eq,
    ContinuousLinearEquiv.symm_apply_apply] at he
  rw [he]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq (by simp)

private theorem real_second_transfer (L : E ≃L[ℝ] F) (g : F → G) (x : E) {M C₂ : ℝ}
    (hg : ‖g (L x)‖ ≤ M) (hd : ‖fderiv ℝ (g ∘ L) x‖ ≤ M)
    (hh : ‖fderiv ℝ (fderiv ℝ (g ∘ L)) x‖ ≤ C₂) (j : ℕ) (hj : j ≤ 2) :
    ‖iteratedFDeriv ℝ j g (L x)‖ ≤
      (max 1 ‖L.symm.toContinuousLinearMap‖)^2 * (C₂+M) := by
  have hC : 0 ≤ C₂ := (norm_nonneg _).trans hh
  have hM : 0 ≤ M := (norm_nonneg _).trans hg
  have hu : ‖iteratedFDeriv ℝ j (g ∘ L) x‖ ≤ C₂+M := by
    interval_cases j
    · rw [norm_iteratedFDeriv_zero]
      exact hg.trans (le_add_of_nonneg_left hC)
    · rw [norm_iteratedFDeriv_one]
      exact hd.trans (le_add_of_nonneg_left hC)
    · rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]
      exact hh.trans (le_add_of_nonneg_right hM)
  rw [mul_comm]
  exact (real_jet_transfer L g x j).trans
    (mul_le_mul hu ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) j).trans
      (pow_le_pow_right₀ (le_max_left _ _) hj)) (by positivity) (add_nonneg hC hM))

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Grad" => SourceLinearMap EU Mat
local notation "Hess" => SourceLinearMap EU Grad

/-- Coordinate estimate uniform in the form and the point of the closed
ball. The two derivative norms use the Euclidean coordinates given by L.
Only the fixed background form is assumed positive. -/
theorem intrinsic_second_on_ball (hb : IsKahler b) (e : Chart n X) (L : EU ≃L[ℝ] V)
    (o : EU) {r : ℝ} (hs : MapsTo L (Metric.closedBall o r) e.val.target) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w : ↥(closedForms n X), ∀ x ∈ Metric.closedBall o r,
      ∀ M C₂ : ℝ, ‖metricMatrix w e (L x)‖ ≤ M →
      ‖(show Grad from fderiv ℝ (metricMatrix w e ∘ L) x)‖ ≤ M →
      ‖(show Hess from fderiv ℝ (fderiv ℝ (metricMatrix w e ∘ L)) x)‖ ≤ C₂ →
      intrinsicSize b w 2 (e.val.symm (L x)) ≤ D * (C₂+M) := by
  have hk := (isCompact_closedBall o r).image L.continuous
  obtain ⟨C,hC,h⟩ := exists_kahler_chart_bound e.val.open_target hk hs.image_subset b e
    Subset.rfl (fun z hz => hb e z hz) 2
  refine ⟨C * (max 1 ‖L.symm.toContinuousLinearMap‖)^2,by positivity,?_⟩
  intro w x hx M C₂ hg hd hh
  rw [intrinsicSize_eq hb w 2 e (e.val.map_target (hs hx)),e.val.right_inv (hs hx),mul_assoc]
  have hM : 0 ≤ M := (norm_nonneg _).trans hg
  have hC₂ : 0 ≤ C₂ := (norm_nonneg _).trans hh
  exact h w (L x) (mem_image_of_mem _ hx) _ (by positivity)
    (real_second_transfer L (metricMatrix w e) x hg hd hh)

end KAWA.OpenDomain
