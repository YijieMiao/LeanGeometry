module

import KAWAYau

import Mathlib.Util.AssertNoSorry

/-! Application to the total mass of an integrated kernel. -/

open MeasureTheory Set Topology
open scoped ENNReal
open KAWA.Yau

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  (H : ℝ → X → X → ℝ)
  (hc : ContinuousOn (fun p : ℝ × X × X ↦ H p.1 p.2.1 p.2.2) (Ioc 0 1 ×ˢ (univ ×ˢ univ)))
  (hn : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y, 0 ≤ H t x y)
  (hm : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, (∫ y, H t x y ∂μ) = 1)

assert_no_sorry KAWA.Yau.integrated_kernel

include hc hn hm in
example : ∃ P : X → ℝ≥0∞, LowerSemicontinuous P ∧ (∀ᵐ y ∂μ, P y ≠ ∞) ∧
    Integrable (fun y ↦ (P y).toReal) μ ∧ ∀ f : X → ℝ, Continuous f →
      (∫ y, f y * (P y).toReal ∂μ) =
        ∫ x, ∫ t in Ioc (0 : ℝ) 1, ∫ y, H t x y * f y ∂μ ∂volume ∂ν :=
  integrated_kernel μ ν H hc hn hm

-- The same representative has the total mass of the source measure.
include hc hn hm in
example : ∃ P : X → ℝ≥0∞, LowerSemicontinuous P ∧ (∀ᵐ y ∂μ, P y ≠ ∞) ∧
    Integrable (fun y ↦ (P y).toReal) μ ∧ (∫ y, (P y).toReal ∂μ) = ν.real univ := by
  obtain ⟨P, hl, he, hi, hf⟩ := integrated_kernel μ ν H hc hn hm
  refine ⟨P, hl, he, hi, ?_⟩
  have h := hf (fun _ ↦ 1) continuous_const
  simp only [one_mul, mul_one] at h
  have hmass (x : X) : (∫ t in Ioc (0 : ℝ) 1, ∫ y, H t x y ∂μ) = 1 := by
    refine (integral_congr_ae (g := fun _ ↦ (1 : ℝ)) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hm t ht x
    · simp [Measure.real, Real.volume_Ioc]
  simp_rw [hmass] at h
  simpa only [integral_const, smul_eq_mul, mul_one] using h
