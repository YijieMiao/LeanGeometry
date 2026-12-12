module

public import KawaQin.NefTrace
import KawaQin.ComponentTrace

/-! # Vanishing of a nef class with zero first mixed intersection, KAWA p. 79 -/

public section
namespace KAWA
open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff
attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w a : ↥(closedForms n X)}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

/-- The argument works in every dimension and on disconnected manifolds. -/
theorem nef_class_zero_of_trace_integral_zero (hw : IsKahler w)
    (ha : IsNef n X (classOf n X a)) (hI : (∫ x, metricTrace hw a x ∂μ(hw)) = 0) :
    classOf n X a = 0 := by
  obtain ⟨u, hu⟩ := exists_componentwise_constant_trace hw a
  let b := a - ddC n X u
  have he : classOf n X b = classOf n X a :=
    ((class_eq_iff n X a b).mpr ⟨u,(sub_add_cancel a (ddC n X u)).symm⟩).symm
  have hb : IsNef n X (classOf n X b) := he.symm ▸ ha
  have hz : b = 0 := by
    apply zero_of_primitive_nef hw hb
    let : IsFiniteMeasure μ(hw) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
    let : (μ(hw)).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
    refine ContMDiffMap.ext fun x ↦ ?_
    change metricTrace hw b x = 0
    by_contra hn
    have hf := (metricTrace hw b).contMDiff.continuous
    have hp := integral_pos_of_integrable_nonneg_ne_zero (μ := μ(hw)) hf
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (metricTrace_nonneg_of_kahler_ray hw (kahler_ray_of_nef hw hb) hu) hn
    exact hp.ne' ((integral_trace_of_class_eq hw he).trans hI)
  rw [← he, hz, map_zero]

theorem firstMixed_eq_zero_iff_of_nef (hn : 0 < n) (hw : IsKahler w)
    (ha : IsNef n X (classOf n X a)) :
    firstMixedIntegral hn hw a = 0 ↔ classOf n X a = 0 := by
  rw [firstMixedIntegral_eq, mul_eq_zero, or_iff_right (factorial_pos_real n).ne',
    div_eq_zero_iff, or_iff_left (Nat.cast_pos.mpr hn : 0 < (n : ℝ)).ne']
  refine ⟨nef_class_zero_of_trace_integral_zero hw ha, fun h ↦ ?_⟩
  rw [integral_trace_of_class_eq hw (h.trans (map_zero (classOf n X)).symm), map_zero]
  exact integral_zero _ _

end KAWA
