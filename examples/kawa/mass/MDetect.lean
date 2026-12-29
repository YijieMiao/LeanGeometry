module

public import MCycle

/-! # Detect pointwise nonnegativity on an open subset by local tests -/

public section
namespace KAWA.Mass
open Filter MeasureTheory Set TopologicalSpace
open scoped Topology Distributions

/-- A continuous density on an open subset is nonnegative there if all its
pairings with nonnegative tests supported in that subset are nonnegative.
No regularity is required beyond the subset. -/
theorem positive_of_tests {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Opens E} {s : Set E}
    (hs : IsOpen s) (hsub : s ⊆ Ω) {f : E → ℝ} (hf : ∀ y ∈ s, ContinuousAt f y)
    (h : ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ s → (∀ z, 0 ≤ φ z) → 0 ≤ ∫ z, φ z * f z ∂μ) :
    ∀ y ∈ s, 0 ≤ f y := by
  intro y hy
  by_contra! hn
  have hnbr : s ∩ {z | f z < 0} ∈ 𝓝 y :=
    inter_mem (hs.mem_nhds hy) ((hf y hy).eventually_lt continuousAt_const hn)
  obtain ⟨U, hu, ho, hyU⟩ := mem_nhds_iff.mp hnbr
  obtain ⟨χ, δ, _, hχ, hχ₁⟩ := LocalRegularization.exists_cutoff
    (Ω := ⟨U, ho⟩) (isCompact_singleton (x := y)) (singleton_subset_iff.mpr hyU)
  have hχs : tsupport χ ⊆ s := χ.tsupport_subset.trans (hu.trans inter_subset_left)
  let φ : 𝓓(Ω, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, hχs.trans hsub⟩
  have hφy : φ y = 1 := hχ₁ y (Metric.self_subset_cthickening {y} (mem_singleton y))
  have hc : Continuous (fun z ↦ φ z * f z) :=
    (φ.continuous.continuousOn.mul (show ContinuousOn f s from
      fun z hz ↦ (hf z hz).continuousWithinAt)).continuous_of_tsupport_subset hs
        (tsupport_mul_subset_left.trans hχs)
  have hstrict : 0 < ∫ z, -(φ z * f z) ∂μ := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := y) hc.neg
      (hc.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right).neg ?_ ?_
    · intro z
      change 0 ≤ -(φ z * f z)
      apply neg_nonneg.mpr
      by_cases hz : z ∈ tsupport χ
      · exact mul_nonpos_of_nonneg_of_nonpos (hχ z) (hu (χ.tsupport_subset hz)).2.le
      · rw [show φ z = 0 from image_eq_zero_of_notMem_tsupport hz, zero_mul]
    · rw [hφy, one_mul]
      exact neg_ne_zero.mpr hn.ne
  rw [integral_neg, neg_pos] at hstrict
  exact hstrict.not_ge (h φ hχs hχ)

end KAWA.Mass
