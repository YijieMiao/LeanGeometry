module

public import YClopen
public import LeanGeometry.Geometry.Kahler.Stokes

/-! # Calabi uniqueness with arbitrary reference and the forced volume multiplier -/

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

variable {b r : ↥(closedForms n X)}

/-- The total integral of a volume ratio is invariant in the class. -/
theorem density_mass (hp : IsKahler p) (hc : classOf n X q = classOf n X b) :
    (∫ x, relativeDet hp q x ∂μ(hp)) = ∫ x, relativeDet hp b x ∂μ(hp) := by
  have h := topPowerIntegral_eq_of_class_eq hp hc
  unfold topPowerIntegral at h
  exact mul_left_cancel₀ (factorial_pos_real n).ne' h

theorem mass_positive [Nonempty X] (hp : IsKahler p) {f : X → ℝ} (hf : Continuous f)
    (h : ∀ x, 0 < f x) : 0 < ∫ x, f x ∂μ(hp) := by
  let : μ(hp).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  obtain ⟨x⟩ := ‹Nonempty X›
  exact integral_pos_of_integrable_nonneg_ne_zero hf
    (integrable_of_continuous_riemannianVolumeMeasure _ hf) (fun y ↦ (h y).le) (h x).ne'

/-- Yau normalization, expressed in the prescribed reference volume.
No connectedness is needed for necessity. -/
theorem multiplier_eq [Nonempty X] (hp : IsKahler p)
    (hc : classOf n X q = classOf n X b) {ρ : FunR} (hρ : ∀ x, 0 < ρ x)
    {k : ℝ} (he : ∀ x, relativeDet hp q x = k * ρ x) :
    k = (∫ x, relativeDet hp b x ∂μ(hp)) / ∫ x, ρ x ∂μ(hp) := by
  have h := density_mass hp hc
  simp_rw [he, integral_const_mul] at h
  exact (eq_div_iff (mass_positive hp ρ.contMDiff.continuous hρ).ne').mpr h

/-- Two cohomologous Kähler metrics with identical volume densities coincide.
Both Stokes identities are taken against the same measure after changing
volume. Equality of the trace comparison forces equality as forms. -/
theorem metric_unique (hp : IsKahler p) (hq : IsKahler q) (hr : IsKahler r)
    (hc : classOf n X q = classOf n X r) (he : ∀ x, relativeDet hp q x = relativeDet hp r x) :
    q = r := by
  have ha : IsExactForm (q - r) := by
    obtain ⟨g, hg⟩ := (class_eq_iff n X q r).mp hc
    rw [hg, add_sub_cancel_left]
    exact isExactForm_ddC g
  have hq0 : (∫ x, metricTrace hq (q - r) x ∂μ(hr)) = 0 := by
    have hi (a : ↥(closedForms n X)) (h : IsKahler a) (f : X → ℝ) :
        (∫ x, f x ∂μ(h)) = ∫ x, relativeDet hp a x * f x ∂μ(hp) :=
      integral_realMetric_eq_integral_det_ratio hp h f
    rw [hi r hr]
    simp_rw [← he]
    rw [← hi q hq]
    exact integral_metricTrace_exact hq ha
  let : μ(hr).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  apply (metricTrace_difference_eq_iff hr hq).mp
  refine ContMDiffMap.ext fun x ↦ ?_
  by_contra hne
  let a := metricTrace hr (q - r)
  let b := metricTrace hq (q - r)
  have ha' := integrable_of_continuous_riemannianVolumeMeasure (realMetric hr) a.contMDiff.continuous
  have hb' := integrable_of_continuous_riemannianVolumeMeasure (realMetric hr) b.contMDiff.continuous
  have hh : 0 < ∫ y, a y - b y ∂μ(hr) :=
    integral_pos_of_integrable_nonneg_ne_zero
      (a.contMDiff.continuous.sub b.contMDiff.continuous) (ha'.sub hb')
      (fun y ↦ sub_nonneg.mpr (metricTrace_difference_le hr hq y)) (sub_ne_zero.mpr (Ne.symm hne))
  rw [integral_sub ha' hb', show (∫ y, a y ∂μ(hr)) = 0 from integral_metricTrace_exact hr ha,
    show (∫ y, b y ∂μ(hr)) = 0 from hq0, sub_zero] at hh
  exact lt_irrefl _ hh

/-- Uniqueness of the solution metric and the positive constant in the
literal solver premise. Only the potential needs a connectedness convention. -/
theorem prescribed_unique [Nonempty X] (hp : IsKahler p)
    {ρ : FunR} (hρ : ∀ x, 0 < ρ x) (hq : IsKahler q) (hr : IsKahler r)
    (hc : classOf n X q = classOf n X b) (hd : classOf n X r = classOf n X b)
    {k l : ℝ} (he : ∀ x, relativeDet hp q x = k * ρ x)
    (hf : ∀ x, relativeDet hp r x = l * ρ x) : q = r ∧ k = l := by
  have hkl := (multiplier_eq hp hc hρ he).trans (multiplier_eq hp hd hρ hf).symm
  exact ⟨metric_unique hp hq hr (hc.trans hd.symm) (fun x ↦ by rw [he, hf, hkl]), hkl⟩

end KAWA.Yau
