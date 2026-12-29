module

import KAWAMass

import Mathlib.Util.AssertNoSorry

open KAWA KAWA.Mass MeasureTheory Set TopologicalSpace
open scoped Distributions

assert_no_sorry KAWA.Mass.positive_of_tests

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Opens E} {s : Set E}
    (hs : IsOpen s) (hsub : s ⊆ Ω) {f : E → ℝ} (hf : ∀ y ∈ s, ContinuousAt f y)
    (h : ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ s → (∀ z, 0 ≤ φ z) → 0 ≤ ∫ z, φ z * f z ∂μ) :
    ∀ y ∈ s, 0 ≤ f y :=
  positive_of_tests μ hs hsub hf h

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

-- Recover a pointwise lower bound on a chart after deleting an arbitrary closed locus.
example (e : Chart n X) {s : Set V} (hs : IsOpen s) (hsub : s ⊆ e.val.target)
    (p : ↥(closedForms n X)) (a : V → (V [⋀^Fin 2]→L[ℝ] ℝ)) (δ : ℝ)
    (ha : ∀ z ∈ s, ContinuousAt a z)
    (h : ∀ φ : 𝓓(domain e, ℝ), tsupport φ ⊆ s → (∀ z, 0 ≤ φ z) → ∀ v : V,
      δ * (∫ z, φ z * p.val e z ![v, Complex.I • v] ∂coordHaar n) ≤
        ∫ z, φ z * a z ![v, Complex.I • v] ∂coordHaar n) :
    ∀ y ∈ s, ∀ v : V, δ * p.val e y ![v, Complex.I • v] ≤ a y ![v, Complex.I • v] := by
  intro y hy v
  let u := ![v, Complex.I • v]
  let F := fun z ↦ a z u
  let G := fun z ↦ p.val e z u
  have hF (z : V) (hz : z ∈ s) : ContinuousAt F z :=
    (ContinuousAlternatingMap.apply ℝ V ℝ u).continuous.continuousAt.comp (ha z hz)
  have hG (z : V) (hz : z ∈ s) : ContinuousAt G z :=
    (ContinuousAlternatingMap.apply ℝ V ℝ u).continuous.continuousAt.comp
      (p.property.2.1 e z (hsub hz)).1.continuousAt
  apply sub_nonneg.mp
  refine positive_of_tests (coordHaar n) (Ω := domain e) hs hsub
    (f := fun z ↦ F z - δ * G z)
    (fun z hz ↦ (hF z hz).sub (continuousAt_const.mul (hG z hz))) ?_ y hy
  intro φ hsφ hφ
  have hi (g : V → ℝ) (hg : ∀ z ∈ s, ContinuousAt g z) :
      Integrable (fun z ↦ φ z * g z) (coordHaar n) := by
    have hc : Continuous (fun z ↦ φ z * g z) :=
      (φ.continuous.continuousOn.mul (show ContinuousOn g s from
        fun z hz ↦ (hg z hz).continuousWithinAt)).continuous_of_tsupport_subset hs
          (tsupport_mul_subset_left.trans hsφ)
    exact hc.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
  simp_rw [mul_sub, mul_left_comm _ δ]
  rw [integral_sub (hi F hF) ((hi G hG).const_mul δ), integral_const_mul, sub_nonneg]
  exact h φ hsφ hφ v

#print axioms KAWA.Mass.positive_of_tests
