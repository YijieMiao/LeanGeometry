module

import YUpper
import YKernel
import Mathlib.Util.AssertNoSorry

/-! A kernel potential with an arbitrary continuous correction is finite
almost everywhere, upper semicontinuous in extended values and integrable. -/

open KAWA.Yau MeasureTheory Filter Set Topology
open scoped ENNReal

assert_no_sorry KAWA.Yau.upper_representative
assert_no_sorry KAWA.Yau.integrated_kernel

example {X : Type*} [TopologicalSpace X] (P : X → ℝ≥0∞) (hP : LowerSemicontinuous P)
    (g : X → ℝ) (hg : Continuous g) :
    ∃ ψ : X → EReal, UpperSemicontinuous ψ ∧ (∀ x, ψ x ≠ ⊤) ∧
      (∀ x, ψ x = ⊥ ↔ P x = ⊤) ∧
      ∀ x, P x ≠ ⊤ → (ψ x).toReal = g x - 2 * (P x).toReal :=
  upper_representative P hP g hg

example {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : ℝ → X → X → ℝ)
    (hc : ContinuousOn (fun p : ℝ × X × X ↦ H p.1 p.2.1 p.2.2) (Ioc 0 1 ×ˢ (univ ×ˢ univ)))
    (hn : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y, 0 ≤ H t x y)
    (hm : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, (∫ y, H t x y ∂μ) = 1)
    (g : X → ℝ) (hg : Continuous g) :
    ∃ ψ : X → EReal, UpperSemicontinuous ψ ∧ (∀ x, ψ x ≠ ⊤) ∧
      (∀ᵐ x ∂μ, ψ x ≠ ⊥) ∧ Integrable (fun x ↦ (ψ x).toReal) μ := by
  obtain ⟨P, hP, he, hi, _⟩ := integrated_kernel μ ν H hc hn hm
  obtain ⟨ψ, hs, ht, hb, hg'⟩ := upper_representative P hP g hg
  refine ⟨ψ, hs, ht, ?_, ?_⟩
  · filter_upwards [he] with x hx
    exact mt (hb x).mp hx
  · have hgi : Integrable g μ := hg.integrable_of_hasCompactSupport (.of_compactSpace g)
    apply (hgi.sub (hi.const_mul 2)).congr
    filter_upwards [he] with x hx
    exact (hg' x hx).symm
