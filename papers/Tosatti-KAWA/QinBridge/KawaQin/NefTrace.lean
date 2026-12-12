module

public import KawaQin.Mixed
public import LeanWorkspace.KAWA.Nef
import LeanWorkspace.KAWA.MetricTracePositive
import LeanWorkspace.KAWA.TraceRigidity

/-! # Testing nef classes by traces against arbitrary Kähler metrics -/

public section
namespace KAWA
open MeasureTheory DifferentialGeometry Filter Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology
attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w b a : ↥(closedForms n X)}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

theorem kahler_ray_of_nef (hw : IsKahler w) (ha : IsNef n X (classOf n X a))
    (t : ℝ) (ht : 0 ≤ t) : classOf n X (w + t • a) ∈ kahlerCone n X := by
  rcases ht.eq_or_lt with h|h
  · rw [← h, zero_smul, add_zero]
    exact ⟨_,hw,rfl⟩
  have hpos : classOf n X (a + t⁻¹ • w) ∈ kahlerCone n X := by
    rw [map_add]
    exact nef_add_kahler n X _ _ ha ⟨_,hw.smul (inv_pos.mpr h),rfl⟩
  obtain ⟨u, hu⟩ := (mem_kahlerCone_iff n X _).mp hpos
  apply (mem_kahlerCone_iff n X _).mpr
  refine ⟨t • u, ?_⟩
  have hp := IsKahler.smul hu h
  rwa [smul_add, smul_add, smul_inv_smul₀ h.ne', add_comm (t • a), ← map_smul] at hp

theorem integral_trace_of_class_eq (hw : IsKahler w)
    (h : classOf n X b = classOf n X a) :
    (∫ x, metricTrace hw b x ∂μ(hw)) = ∫ x, metricTrace hw a x ∂μ(hw) := by
  obtain ⟨φ, rfl⟩ := (class_eq_iff n X b a).mp h
  let : IsFiniteMeasure μ(hw) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hi (c : ↥(closedForms n X)) : Integrable (fun x ↦ metricTrace hw c x) μ(hw) :=
    (metricTrace hw c).contMDiff.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [map_add]
  change (∫ x, metricTrace hw a x + metricTrace hw (ddC n X φ) x ∂μ(hw)) = _
  rw [integral_add (hi _) (hi _), integral_metricTrace_exact hw (isExactForm_ddC φ), add_zero]

/-- No smooth nonnegative representative of a nef class is required. -/
theorem integral_trace_nonneg_of_nef (hw : IsKahler w) (ha : IsNef n X (classOf n X a)) :
    0 ≤ ∫ x, metricTrace hw a x ∂μ(hw) := by
  let : IsFiniteMeasure μ(hw) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hi (c : ↥(closedForms n X)) : Integrable (fun x ↦ metricTrace hw c x) μ(hw) :=
    (metricTrace hw c).contMDiff.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let f := fun t : ℝ ↦ (∫ x, metricTrace hw a x ∂μ(hw)) + t * ∫ x, metricTrace hw w x ∂μ(hw)
  have h : Ioi (0 : ℝ) ⊆ {t | 0 ≤ f t} := by
    intro t ht
    have hp : classOf n X (a + t • w) ∈ kahlerCone n X := by
      rw [map_add]
      exact nef_add_kahler n X _ _ ha ⟨_,hw.smul ht,rfl⟩
    obtain ⟨c, hc, he⟩ := hp
    have hpos : 0 ≤ ∫ x, metricTrace hw c x ∂μ(hw) := integral_nonneg (metricTrace_nonneg hw hc)
    rw [integral_trace_of_class_eq hw he, map_add, map_smul] at hpos
    change 0 ≤ ∫ x, metricTrace hw a x + t * metricTrace hw w x ∂μ(hw) at hpos
    rw [integral_add (hi a) ((hi w).const_mul t), integral_const_mul] at hpos
    exact hpos
  have hc : Continuous f := continuous_const.add (continuous_id.mul continuous_const)
  have he := closure_minimal h (isClosed_le continuous_const hc)
  rw [closure_Ioi] at he
  have h0 : 0 ≤ f 0 := he (Set.mem_Ici.mpr le_rfl)
  simpa only [f, zero_mul, add_zero] using h0

theorem zero_of_primitive_nef (hw : IsKahler w) (ha : IsNef n X (classOf n X a))
    (h : metricTrace hw a = 0) : a = 0 := by
  by_contra hn
  obtain ⟨_,hb,hneg⟩ := (primitive_negative_integral hw a h hn).exists
  exact (hneg μ(hb) (riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _)
    (riemannianVolumeMeasure_isOpenPosMeasure _)).not_ge (integral_trace_nonneg_of_nef hb ha)

end KAWA
