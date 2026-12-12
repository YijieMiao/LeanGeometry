module

public import KawaQin.TopPower
public import LeanWorkspace.KAWA.VolumeGrowth
import LeanWorkspace.KAWA.MetricTracePositive
import LeanWorkspace.KAWA.TraceRigidity
import Mathlib.Tactic.Linarith

/-!
# Rigidity of bounded top powers on Kähler rays

A representative with componentwise constant trace has nonnegative trace
if its class generates a ray of Kähler classes. Bounded volume forces its
first variation to vanish. Strict trace negativity for primitive forms
then rules out every nonzero representative of this kind.
-/

public section
namespace KAWA
open MeasureTheory DifferentialGeometry Filter
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w b a : ↥(closedForms n X)}
local notation "J" => realEuclideanModel n
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure J X (realMetric h)

/-- Total real Riemannian volume, including the empty manifold. -/
@[expose] noncomputable def kahlerMetricVolume (hw : IsKahler w) : ℝ :=
  ∫ _ : X, (1 : ℝ) ∂μ(hw)

theorem kahlerMetricVolume_nonneg (hw : IsKahler w) : 0 ≤ kahlerMetricVolume hw :=
  integral_nonneg fun _ ↦ zero_le_one

theorem kahlerMetricVolume_pos [Nonempty X] (hw : IsKahler w) :
    0 < kahlerMetricVolume hw := by
  let : IsFiniteMeasure μ(hw) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let : (μ(hw)).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  rw [kahlerMetricVolume, integral_const, smul_eq_mul, mul_one]
  exact ENNReal.toReal_pos (isOpen_univ.measure_pos _ Set.univ_nonempty).ne' (measure_ne_top _ _)

theorem topPowerIntegral_nonneg_of_mem (hw : IsKahler w)
    (h : classOf n X a ∈ kahlerCone n X) : 0 ≤ topPowerIntegral hw a := by
  obtain ⟨b, hb, he⟩ := h
  rw [← topPowerIntegral_eq_of_class_eq hw he, topPowerIntegral_eq_volume hw hb]
  exact mul_nonneg (factorial_pos_real n).le (kahlerMetricVolume_nonneg hb)

theorem topPowerIntegral_pos_of_mem [Nonempty X] (hw : IsKahler w)
    (h : classOf n X a ∈ kahlerCone n X) : 0 < topPowerIntegral hw a := by
  obtain ⟨b, hb, he⟩ := h
  rw [← topPowerIntegral_eq_of_class_eq hw he, topPowerIntegral_eq_volume hw hb]
  exact mul_pos (factorial_pos_real n) (kahlerMetricVolume_pos hb)

/-- An upper bound on the positive half-line forces the integral of the
trace to vanish at every positive member, even at negative parameter values. -/
theorem trace_integral_zero_of_bounded_ray (hw : IsKahler w)
    (hk : ∀ t : ℝ, 0 ≤ t → classOf n X (w + t • a) ∈ kahlerCone n X)
    {C : ℝ} (hC : ∀ t : ℝ, 0 ≤ t → topPowerIntegral hw (w + t • a) ≤ C)
    (t : ℝ) (ht : IsKahler (w + t • a)) :
    (∫ x, metricTrace ht a x ∂μ(ht)) = 0 := by
  obtain ⟨p, _, he, hd⟩ := topPowerIntegral_variation hw w a
  have hp := VolumeGrowth.eq_C_of_bounded p (L := 0) (U := C) fun r hr ↦ by
    rw [he]
    exact ⟨topPowerIntegral_nonneg_of_mem hw (hk r hr), hC r hr⟩
  have hh := hd t ht
  rw [hp, Polynomial.derivative_C, Polynomial.eval_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (factorial_pos_real n).ne'

theorem integral_first_variation_zero (hw : IsKahler w)
    (hk : ∀ t : ℝ, 0 ≤ t → classOf n X (w + t • a) ∈ kahlerCone n X)
    {C : ℝ} (hC : ∀ t : ℝ, 0 ≤ t → topPowerIntegral hw (w + t • a) ≤ C) :
    (∫ x, metricTrace hw a x ∂μ(hw)) = 0 := by
  have he : w + (0 : ℝ) • a = w := by rw [zero_smul, add_zero]
  have h := trace_integral_zero_of_bounded_ray hw hk hC 0 (he.symm ▸ hw)
  simpa only [he] using h

/-- A maximum of the potential on each component detects the sign of a
componentwise constant trace. This avoids any connectedness assumption. -/
theorem metricTrace_nonneg_of_kahler_ray (hw : IsKahler w)
    (hk : ∀ t : ℝ, 0 ≤ t → classOf n X (w + t • a) ∈ kahlerCone n X)
    (hc : ∀ x : X, ∃ c : ℝ, ∀ y ∈ connectedComponent x, metricTrace hw a y = c)
    (x : X) : 0 ≤ metricTrace hw a x := by
  let : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (Fin n → ℂ) X
  obtain ⟨c, he⟩ := hc x
  rw [he _ mem_connectedComponent]
  by_contra! hn
  have hpos : 0 < -c := neg_pos.mpr hn
  let t := ((n : ℝ) + 1) / (-c)
  have ht : 0 ≤ t := (div_pos (by positivity : 0 < (n : ℝ) + 1) hpos).le
  obtain ⟨φ, hφ⟩ := (mem_kahlerCone_iff n X _).mp (hk t ht)
  have hs : IsCompact (connectedComponent x) := isClosed_connectedComponent.isCompact
  obtain ⟨p,hp,hm⟩ := hs.exists_isMaxOn ⟨x,mem_connectedComponent⟩
    φ.contMDiff.continuous.continuousOn
  have hΔ := (complexLaplacian_maximum hw φ
    (hm.isLocalMax (isOpen_connectedComponent.mem_nhds hp))).2
  rw [complexLaplacian_eq_trace] at hΔ
  have h := metricTrace_nonneg hw hφ p
  rw [map_add, map_add, map_smul] at h
  change 0 ≤ metricTrace hw w p + t * metricTrace hw a p + metricTrace hw (ddC n X φ) p at h
  rw [he p hp, metricTrace_self] at h
  have heq : t * (-c) = (n : ℝ) + 1 := div_mul_cancel₀ _ hpos.ne'
  linarith

/-- No Hodge index inequality is assumed. The zero-trace representative
is tested against a small positive variation of the initial metric. -/
theorem zero_of_bounded_kahler_ray_constant_trace (hw : IsKahler w)
    (hk : ∀ t : ℝ, 0 ≤ t → classOf n X (w + t • a) ∈ kahlerCone n X)
    {C : ℝ} (hC : ∀ t : ℝ, 0 ≤ t → topPowerIntegral hw (w + t • a) ≤ C)
    (hc : ∀ x : X, ∃ c : ℝ, ∀ y ∈ connectedComponent x, metricTrace hw a y = c) :
    a = 0 := by
  have htr : metricTrace hw a = 0 := by
    let : IsFiniteMeasure μ(hw) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
    let : (μ(hw)).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
    refine ContMDiffMap.ext fun x ↦ ?_
    change metricTrace hw a x = 0
    by_contra hn
    have hf := (metricTrace hw a).contMDiff.continuous
    have hp := integral_pos_of_integrable_nonneg_ne_zero (μ := μ(hw)) hf
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (metricTrace_nonneg_of_kahler_ray hw hk hc) hn
    exact hp.ne' (integral_first_variation_zero hw hk hC)
  by_contra hn
  obtain ⟨t,ht,hneg⟩ := (primitive_negative_integral hw a htr hn).exists
  have hlt := hneg μ(ht) (riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _)
    (riemannianVolumeMeasure_isOpenPosMeasure _)
  exact hlt.ne (trace_integral_zero_of_bounded_ray hw hk hC t ht)

end KAWA
