module

public import KawaQin.Gradient
public import LeanWorkspace.KAWA.Pluriharmonic
import Mathlib.Tactic.Linarith

/-! # The scalar equation in the real Euclidean model for Lemma 2.1 -/

public section
namespace KAWA
open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w a : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- The real scalar equation has twice the trace as its right hand side. -/
theorem integral_twice_trace_eq_zero (hw : IsKahler w) (ha : IsExactForm a) :
    (∫ x, smoothRealModelEquiv ((2 : ℝ) • metricTrace hw a) x
      ∂(riemannianVolumeMeasure J X (realMetric hw))) = 0 := by
  change (∫ x, (2 : ℝ) * metricTrace hw a x ∂(riemannianVolumeMeasure J X (realMetric hw))) = 0
  rw [integral_const_mul, integral_metricTrace_exact hw ha, mul_zero]

/-- Precisely the Laplace-Beltrami equation, expressed with div grad. -/
theorem real_poisson_iff_potential (hw : IsKahler w) (ha : IsExactForm a)
    (u : C^∞⟮J, X; ℝ⟯) :
    (∀ x, Formula.divergenceG (realMetric hw) (gradG (I := J) (realMetric hw) u) x =
      smoothRealModelEquiv ((2 : ℝ) • metricTrace hw a) x) ↔
        ddC n X (smoothRealModelEquiv.symm u) = a := by
  obtain ⟨v, rfl⟩ := smoothRealModelEquiv.surjective u
  rw [Equiv.symm_apply_apply, ← exact_poisson_iff_ddC hw ha]
  constructor
  · intro h
    refine ContMDiffMap.ext fun x ↦ ?_
    have he := h x
    rw [divergenceG_gradG_eq_twice_complexLaplacian] at he
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) he
  · intro h x
    rw [divergenceG_gradG_eq_twice_complexLaplacian, h]
    rfl

/-- Dimension zero does not require a Poisson solver. -/
theorem exact_zero_dimensional (hw : IsKahler w) (ha : IsExactForm a) (hn : n = 0) :
    a = 0 := by
  subst n
  apply exact_primitive_eq_zero hw ha
  refine ContMDiffMap.ext fun x ↦ ?_
  let e := achart (Fin 0 → ℂ) x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have h := metricTrace_apply hw a e (e.val.map_source hx)
  rw [e.val.left_inv hx, Matrix.trace, Finset.sum_of_isEmpty] at h
  exact Complex.ofReal_injective (h.trans Complex.ofReal_zero.symm)

end KAWA
