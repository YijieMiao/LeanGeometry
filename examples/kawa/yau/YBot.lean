module

public import YBalance

/-! # Excluding positive infinity in an upper semicontinuous representative -/

public section
noncomputable section
namespace KAWA.Yau
open KAWA.Mass
open MeasureTheory DifferentialGeometry Filter Set Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

/-- Passage to the extended range used in the null-locus argument. -/
theorem to_withBot {Z : Type*} [TopologicalSpace Z] {ψ : Z → EReal}
    (hψ : UpperSemicontinuous ψ) (ht : ∀ z, ψ z ≠ ⊤) :
    ∃ u : Z → WithBot ℝ, UpperSemicontinuous u ∧ (∀ x, u x = ⊥ ↔ ψ x = ⊥) ∧
      ∀ x, (u x).unbotD 0 = (ψ x).toReal := by
  classical
  let u (x : Z) : WithBot ℝ := if ψ x = ⊥ then ⊥ else ((ψ x).toReal : WithBot ℝ)
  have he (x : Z) (a : ℝ) : u x < (a : WithBot ℝ) ↔ ψ x < (a : EReal) := by
    by_cases hx : ψ x = ⊥
    · simp [u, hx]
    rw [show u x = ((ψ x).toReal : WithBot ℝ) from ite_eq_right hx, WithBot.coe_lt_coe,
      ← EReal.coe_lt_coe_iff, EReal.coe_toReal (ht x) hx]
  refine ⟨u, ?_,fun x ↦ by simp [u],fun x ↦ ?_⟩
  · apply upperSemicontinuous_iff_isOpen_preimage.mpr
    intro a
    cases a with
    | bot => simp
    | coe a =>
      have heq : u ⁻¹' Iio ↑a = ψ ⁻¹' Iio ↑a := Set.ext fun x ↦ he x a
      rw [heq]
      exact upperSemicontinuous_iff_isOpen_preimage.mp hψ _
  · by_cases hx : ψ x = ⊥ <;> simp [u,hx]

end KAWA.Yau
