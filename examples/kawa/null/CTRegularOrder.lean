module

public import CTRegularKernel
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Local order-zero estimates for positive distributions

A distribution here is a continuous linear functional on Mathlib test functions.
After multiplication by a compactly supported cutoff, positivity alone gives
a bound in the uniform norm. Hahn–Banach then extends the functional to all
bounded continuous functions. Neither an order-zero bound nor a representation
by measures is required as an extra hypothesis.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric TopologicalSpace MeasureTheory
open scoped ContDiff BoundedContinuousFunction Distributions

namespace KAWA.LocalRegularization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Opens E}

/-- Multiplication by a cutoff in the chart, applied to a test on the whole model space. -/
def cut (χ : 𝓓(Ω, ℝ)) : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] 𝓓(Ω, ℝ) where
  toFun ψ :=
    ⟨fun y ↦ χ y * ψ y, χ.contDiff.mul ψ.contDiff, χ.hasCompactSupport.mul_right,
      (closure_mono (Function.support_mul_subset_left _ _)).trans χ.tsupport_subset⟩
  map_add' := by
    intro ψ φ
    ext y
    exact mul_add (χ y) (ψ y) (φ y)
  map_smul' := by
    intro a ψ
    ext y
    exact mul_left_comm (χ y) a (ψ y)

@[simp] theorem cut_apply (χ : 𝓓(Ω, ℝ)) (ψ : 𝓓((⊤ : Opens E), ℝ)) (y : E) :
    cut χ ψ y = χ y * ψ y := rfl

/-- A positive distribution is bounded in the uniform norm on a fixed cutoff. -/
theorem norm_cut_le (T : 𝓓(Ω, ℝ) →L[ℝ] ℝ)
    (hT : ∀ φ : 𝓓(Ω, ℝ), (∀ y, 0 ≤ φ y) → 0 ≤ T φ)
    (χ : 𝓓(Ω, ℝ)) (hχ : ∀ y, 0 ≤ χ y) (ψ : 𝓓((⊤ : Opens E), ℝ)) :
    ‖T (cut χ ψ)‖ ≤ T χ * ‖TestFunction.toBoundedContinuousFunctionCLM ℝ ψ‖ := by
  let C := ‖TestFunction.toBoundedContinuousFunctionCLM ℝ ψ‖
  have hbound (y : E) : -C ≤ ψ y ∧ ψ y ≤ C := by
    rw [← abs_le, ← Real.norm_eq_abs]
    exact BoundedContinuousFunction.norm_coe_le_norm
      (TestFunction.toBoundedContinuousFunctionCLM ℝ ψ) y
  have h₁ := hT (C • χ + cut χ ψ) (fun y ↦ by
    change 0 ≤ C * χ y + χ y * ψ y
    rw [mul_comm C, ← mul_add]
    exact mul_nonneg (hχ y) (neg_le_iff_add_nonneg'.mp (hbound y).1))
  have h₂ := hT (C • χ - cut χ ψ) (fun y ↦ by
    change 0 ≤ C * χ y - χ y * ψ y
    rw [mul_comm C, ← mul_sub]
    exact mul_nonneg (hχ y) (sub_nonneg.mpr (hbound y).2))
  rw [map_add, map_smul, smul_eq_mul] at h₁
  rw [map_sub, map_smul, smul_eq_mul] at h₂
  rw [Real.norm_eq_abs, abs_le, mul_comm (T χ)]
  exact ⟨neg_le_iff_add_nonneg'.mpr h₁, sub_nonneg.mp h₂⟩

/-- Obtain a single continuous linear extension for all translated kernels and their
derivatives, with no choice of extension depending on the center or on the scale. -/
theorem exists_extension_of_positive (T : 𝓓(Ω, ℝ) →L[ℝ] ℝ)
    (hT : ∀ φ : 𝓓(Ω, ℝ), (∀ y, 0 ≤ φ y) → 0 ≤ T φ)
    (χ : 𝓓(Ω, ℝ)) (hχ : ∀ y, 0 ≤ χ y) :
    ∃ L : (E →ᵇ ℝ) →L[ℝ] ℝ, ∀ ψ : 𝓓((⊤ : Opens E), ℝ),
      L (TestFunction.toBoundedContinuousFunctionCLM ℝ ψ) = T (cut χ ψ) := by
  let j : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] (E →ᵇ ℝ) :=
    (TestFunction.toBoundedContinuousFunctionCLM ℝ).toLinearMap
  let e := LinearEquiv.ofInjective j (TestFunction.injective_toBoundedContinuousFunctionCLM ℝ)
  let g := (T.toLinearMap.comp (cut χ)).comp e.symm.toLinearMap
  have hg (ψ : j.range) : ‖g ψ‖ ≤ T χ * ‖ψ‖ := by
    have h := norm_cut_le T hT χ hχ (e.symm ψ)
    change ‖g ψ‖ ≤ T χ * ‖j (e.symm ψ)‖ at h
    rw [LinearEquiv.ofInjective_symm_apply] at h
    exact h
  obtain ⟨L, hL, _⟩ := exists_extension_norm_eq j.range (g.mkContinuous (T χ) hg)
  refine ⟨L, fun ψ ↦ ?_⟩
  have h := hL (e ψ)
  change L (j ψ) = T (cut χ (e.symm (e ψ))) at h
  rw [e.symm_apply_apply] at h
  exact h

/-- Obtain one test cutoff equal to one on a fixed closed neighborhood of a compact set. -/
theorem exists_cutoff [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) (hΩ : K ⊆ Ω) :
    ∃ (χ : 𝓓(Ω, ℝ)) (δ : ℝ), 0 < δ ∧ (∀ y, 0 ≤ χ y) ∧
      ∀ y ∈ cthickening δ K, χ y = 1 := by
  obtain ⟨r, hr, hrΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hΩ
  obtain ⟨χ, hχ, hχ₀, hχs, hχ₁⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) isOpen_thickening isClosed_cthickening
      (cthickening_subset_thickening' hr (half_lt_self hr) K)
  have hs : tsupport χ ⊆ cthickening r K := by
    rw [tsupport, hχs]
    exact closure_thickening_subset_cthickening _ _
  have hc : HasCompactSupport χ := hK.cthickening.of_isClosed_subset (isClosed_tsupport χ) hs
  exact ⟨⟨χ, hχ, hc, hs.trans hrΩ⟩, r / 2, half_pos hr,
    fun y ↦ (hχ₀ (mem_range_self y)).1, fun y hy ↦ (hχ₁ y).mp hy⟩

end KAWA.LocalRegularization
