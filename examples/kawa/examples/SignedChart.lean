module

public import PlaneVolume
public import RuledVolume
public import LeanGeometry.Geometry.Kahler.FormOpen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The affine integration formula for all signed real (1,1)-forms

Second symmetric differences in a Kähler direction recover the leading
coefficient without needing a positivity hypothesis on the test form.
-/

public section
noncomputable section
namespace KAWA
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology ContDiff Manifold
attribute [local instance] realEuclideanModel_manifold
local notation "E" => EuclideanSpace ℂ (Fin 2)
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

private theorem symmetric_integral {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {f g h k : D → ℝ} {r : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (he : ∀ z, f z + g z = 2 * h z + 2 * r^2 * k z) :
    (∫ z, f z ∂μ) + (∫ z, g z ∂μ) =
      2 * (∫ z, h z ∂μ) + 2 * r^2 * (∫ z, k z ∂μ) := by
  have hfk : f + g - (fun z ↦ 2 * h z) = (fun z ↦ 2 * r^2 * k z) := by
    funext z
    simp only [Pi.sub_apply,Pi.add_apply,he,add_sub_cancel_left]
  have hi : (∫ z, (f+g - (fun z ↦ 2 * h z)) z ∂μ) = 2 * r^2 * (∫ z, k z ∂μ) := by
    rw [hfk,integral_const_mul]
  have hfg : Integrable (fun z ↦ f z + g z) μ := hf.add hg
  simp only [Pi.sub_apply,Pi.add_apply] at hi
  rw [integral_sub hfg (hh.const_mul 2),integral_add hf hg,integral_const_mul] at hi
  linarith

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℂ,V) ω X]
  [T2Space X] [CompactSpace X] [Nonempty X] {w : ↥(closedForms 2 X)}

omit [IsManifold 𝓘(ℂ,V) ω X] [T2Space X] [CompactSpace X] [Nonempty X] in
private theorem symmetric_det (p q : ↥(closedForms 2 X)) (e : Chart 2 X) (z : V) (t : ℝ) :
    (metricMatrix (p + t • q) e z).det.re + (metricMatrix (p + (-t) • q) e z).det.re =
      2 * (metricMatrix p e z).det.re + 2 * t^2 * (metricMatrix q e z).det.re := by
  simp only [metricMatrix_add,metricMatrix_smul,Matrix.det_fin_two,Matrix.add_apply,
    Matrix.smul_apply,Complex.sub_re,Complex.mul_re,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

omit [Nonempty X] in
theorem symmetric_top (hw : IsKahler w) (p : ↥(closedForms 2 X)) (r : ℝ) :
    topPowerIntegral hw (w + r • p) + topPowerIntegral hw (w + (-r) • p) =
      2 * topPowerIntegral hw w + 2 * r^2 * topPowerIntegral hw p := by
  let μ := riemannianVolumeMeasure (realEuclideanModel 2) X (realMetric hw)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hi (a : ↥(closedForms 2 X)) : Integrable (relativeDet hw a) μ :=
    (continuous_relativeDet hw a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := symmetric_integral (k := relativeDet hw p) (r := r) (hi (w + r • p)) (hi (w + (-r) • p))
    (hi w) (fun z ↦ by
      unfold relativeDet
      rw [← add_div,symmetric_det,add_div,mul_div_assoc,mul_div_assoc])
  unfold topPowerIntegral
  rw [← mul_add,he]
  ring

theorem signed_chart_top (e : Chart 2 X)
    (h : ∀ (p : ↥(closedForms 2 X)) (hp : IsKahler p),
      letI : MeasurableSpace E := borel E
      letI : BorelSpace E := ⟨rfl⟩
      kahlerMetricVolume hp = 4 * ∫ y : E, (metricMatrix p e y.ofLp).det.re)
    (hw : IsKahler w) (q : ↥(closedForms 2 X)) :
    letI : MeasurableSpace E := borel E
    letI : BorelSpace E := ⟨rfl⟩
    topPowerIntegral hw q = 8 * ∫ y : E, (metricMatrix q e y.ofLp).det.re := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let f := fun (p : ↥(closedForms 2 X)) (y : E) ↦ (metricMatrix p e y.ofLp).det.re
  have hn (p : ↥(closedForms 2 X)) (hp : IsKahler p) :
      topPowerIntegral hw p = 8 * ∫ y, f p y := by
    rw [topPowerIntegral_eq_volume hw hp,← kahlerMetricVolume,h p hp]
    norm_num [Nat.factorial,f]
    ring
  have hi (p : ↥(closedForms 2 X)) (hp : IsKahler p) : Integrable (f p) volume := by
    by_contra h'
    have hpos := topPowerIntegral_pos_of_mem (a := p) hw ⟨_,hp,rfl⟩
    rw [hn p hp,integral_undef h',mul_zero] at hpos
    exact lt_irrefl _ hpos
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, IsKahler (w + (-t) • q) := by
    have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : ℝ))
    exact hneg.eventually (eventually_kahler_variation hw q)
  obtain ⟨t,ht,hp,hm⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_kahler_variation hw q).and h₁).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).exists
  have hr : 0 < t := ht
  have hk := symmetric_integral (r := t) (k := f q) (hi _ hp) (hi _ hm) (hi _ hw)
    (fun y ↦ symmetric_det w q e y.ofLp t)
  have he := symmetric_top hw q t
  rw [hn _ hp,hn _ hm,hn _ hw] at he
  apply mul_left_cancel₀ (pow_pos hr 2).ne'
  change t^2 * topPowerIntegral hw q = t^2 * (8 * ∫ y, f q y)
  linarith only [hk,he]

end KAWA
