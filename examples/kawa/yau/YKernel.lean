module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Integrating a normalized kernel over a finite source measure and positive time

The density is extended nonnegative real valued. It can be infinite at
individual points. Fatou's lemma gives lower semicontinuity before the
almost everywhere finite representative is used in the weak identity.
-/

public section
noncomputable section
namespace KAWA.Yau
open MeasureTheory Filter Function Set Topology
open scoped ENNReal

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

set_option maxHeartbeats 600000

/-- An extended integral of a jointly measurable field of continuous
nonnegative densities on a compact space. -/
private theorem integrate_field {A : Type*} [MeasurableSpace A]
    (μ : Measure X) (σ : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    (D : A → X → ℝ) (hd : Measurable (uncurry D)) (hc : ∀ a, Continuous (D a))
    (hn : ∀ a y, 0 ≤ D a y) (hm : ∀ᵐ a ∂σ, (∫ y, D a y ∂μ) = 1) :
    ∃ P : X → ℝ≥0∞, LowerSemicontinuous P ∧ (∀ᵐ y ∂μ, P y ≠ ∞) ∧
      Integrable (fun y ↦ (P y).toReal) μ ∧
      ∀ f : X → ℝ, Continuous f →
        Integrable (fun a ↦ ∫ y, D a y * f y ∂μ) σ ∧
        (∫ y, f y * (P y).toReal ∂μ) = ∫ a, ∫ y, D a y * f y ∂μ ∂σ := by
  let P (y : X) := ∫⁻ a, ENNReal.ofReal (D a y) ∂σ
  have hl : LowerSemicontinuous P := by
    apply lowerSemicontinuous_iff_le_liminf.mpr
    intro x
    let F (y : X) (a : A) := ENNReal.ofReal (D a y)
    have hf (y : X) : Measurable (F y) :=
      (hd.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
    refine le_trans (b := ∫⁻ a, liminf (fun y ↦ F y a) (𝓝 x) ∂σ) ?_ (lintegral_liminf_le hf)
    apply lintegral_mono
    intro a
    have ht : Tendsto (fun y ↦ F y a) (𝓝 x) (𝓝 (F x a)) :=
      (ENNReal.continuous_ofReal.comp (hc a)).tendsto x
    exact ht.liminf_eq.ge
  have hi : Integrable (uncurry D) (σ.prod μ) := by
    apply (integrable_prod_iff hd.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun a ↦
      (hc a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
    apply (integrable_const (μ := σ) (1 : ℝ)).congr
    filter_upwards [hm] with a ha
    change 1 = ∫ y, ‖D a y‖ ∂μ
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hn a _)] using ha.symm
  have he (y : X) : (P y).toReal = ∫ a, D a y ∂σ :=
    (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun a ↦ hn a y)
      (hd.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).symm
  have hfin : ∀ᵐ y ∂μ, P y ≠ ∞ := by
    filter_upwards [hi.prod_left_ae] with y hy
    exact hy.lintegral_lt_top.ne
  refine ⟨P, hl, hfin, hi.integral_prod_right.congr (Eventually.of_forall fun y ↦
    (he y).symm), fun f hf ↦ ?_⟩
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hdf : Integrable (uncurry fun a y ↦ D a y * f y) (σ.prod μ) :=
    hi.mul_bdd (hf.measurable.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ hC p.2 (mem_univ _))
  refine ⟨hdf.integral_prod_left, ?_⟩
  rw [integral_integral_swap hdf]
  apply integral_congr_ae
  refine Eventually.of_forall fun y ↦ ?_
  change f y * (P y).toReal = ∫ a, D a y * f y ∂σ
  rw [he, integral_mul_const, mul_comm]

/-- A single lower semicontinuous extended density integrates a positive
normalized kernel up to time one, simultaneously for all continuous tests.
No bound uniform in time near zero is needed. -/
theorem integrated_kernel (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : ℝ → X → X → ℝ)
    (hc : ContinuousOn (fun p : ℝ × X × X ↦ H p.1 p.2.1 p.2.2)
      (Ioc 0 1 ×ˢ (univ ×ˢ univ)))
    (hn : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y, 0 ≤ H t x y)
    (hm : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, (∫ y, H t x y ∂μ) = 1) :
    ∃ P : X → ℝ≥0∞, LowerSemicontinuous P ∧ (∀ᵐ y ∂μ, P y ≠ ∞) ∧
      Integrable (fun y ↦ (P y).toReal) μ ∧
      ∀ f : X → ℝ, Continuous f →
        (∫ y, f y * (P y).toReal ∂μ) = ∫ x, ∫ t in Ioc (0 : ℝ) 1,
          ∫ y, H t x y * f y ∂μ ∂volume ∂ν := by
  classical
  let S := Ioc (0 : ℝ) 1
  have hS : MeasurableSet S := measurableSet_Ioc
  let τ := volume.restrict S
  let D (p : X × ℝ) (y : X) := if p.2 ∈ S then H p.2 p.1 y else 0
  have hd : Measurable (uncurry D) := by
    let A : Set ((X × ℝ) × X) := {p | p.1.2 ∈ S}
    let e (p : (X × ℝ) × X) := (p.1.2, p.1.1, p.2)
    have he : Continuous e :=
      continuous_fst.snd.prodMk (continuous_fst.fst.prodMk continuous_snd)
    have hf : ContinuousOn (fun p : (X × ℝ) × X ↦ H p.1.2 p.1.1 p.2) A :=
      hc.comp he.continuousOn (fun _ hp ↦ ⟨hp, mem_univ _, mem_univ _⟩)
    have hA : MeasurableSet A := measurable_fst.snd hS
    exact hf.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) hA
  have hd' (p : X × ℝ) : Continuous (D p) := by
    by_cases hp : p.2 ∈ S
    · simp only [D, ite_eq_left hp]
      have he : Continuous (fun y : X ↦ (p.2, p.1, y)) :=
        continuous_const.prodMk (continuous_const.prodMk continuous_id)
      exact hc.comp_continuous he (fun _ ↦ ⟨hp, mem_univ _, mem_univ _⟩)
    · simp only [D, ite_eq_right hp]
      exact continuous_const
  have hn' (p : X × ℝ) (y : X) : 0 ≤ D p y := by
    by_cases hp : p.2 ∈ S
    · simpa only [D, ite_eq_left hp] using hn p.2 hp p.1 y
    · simp only [D, ite_eq_right hp, le_refl]
  have hm' : ∀ᵐ p ∂ν.prod τ, (∫ y, D p y ∂μ) = 1 := by
    have h : ∀ᵐ p ∂ν.prod τ, p.2 ∈ S :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hS)
    filter_upwards [h] with p hp
    simp only [D, ite_eq_left hp]
    exact hm p.2 hp p.1
  obtain ⟨P, hl, he, hi, hf⟩ := integrate_field μ (ν.prod τ) D hd hd' hn' hm'
  refine ⟨P, hl, he, hi, fun f hc' ↦ ?_⟩
  obtain ⟨hit, ht⟩ := hf f hc'
  rw [ht, integral_prod _ hit]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hS] with t h
  simp only [D, ite_eq_left h]

end KAWA.Yau
