module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith

/-! # The one-dimensional weak fundamental theorem of calculus -/

public section
noncomputable section
namespace BoundaryMinimizers
open Set Filter Topology MeasureTheory
open scoped ContDiff

/-- Distributional derivative on the interior of the interval; endpoints have
zero Lebesgue measure. -/
@[expose] def HasWeakIntervalDeriv (f g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
    (∫ x in a..b, f x * deriv φ x) = -(∫ x in a..b, g x * φ x)

private theorem test_primitive {a b : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ioo a b) (hz : ∫ x, φ x = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo a b ∧ deriv ψ = φ := by
  let ψ (x : ℝ) := ∫ t in a..x, φ t
  have hd (x) : HasDerivAt ψ (φ x) x := intervalIntegral.integral_hasDerivAt_right
    (hφ.continuous.intervalIntegrable ..) hφ.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hφ.continuous.continuousAt
  have he : deriv ψ = φ := funext fun x => (hd x).deriv
  have hψ : ContDiff ℝ ∞ ψ := contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt,he ▸ hφ⟩
  by_cases hn : (tsupport φ).Nonempty
  · obtain ⟨c,hc,hmin⟩ := hs.exists_isMinOn hn (continuousOn_id (s := tsupport φ))
    obtain ⟨d,hd',hmax⟩ := hs.exists_isMaxOn hn (continuousOn_id (s := tsupport φ))
    have within : tsupport φ ⊆ Icc c d := fun t ht => ⟨hmin ht,hmax ht⟩
    have hcd : Function.support ψ ⊆ Icc c d := by
      apply Function.support_subset_iff'.mpr
      intro x hx
      rcases not_and_or.mp hx with h | h
      · have hxc : x < c := lt_of_not_ge h
        have hac := (hsub hc).1
        have ht : EqOn φ (fun _ => 0) (uIcc a x) := fun t ht =>
          image_eq_zero_of_notMem_tsupport (fun hh => by
            have hct := (within hh).1
            have := ht.2
            change t ≤ max a x at this
            grind)
        exact (intervalIntegral.integral_congr ht).trans (by simp)
      · have hdx : d < x := lt_of_not_ge h
        have had : a < d := (hsub hd').1
        change ∫ t in a..x, φ t = 0
        rw [intervalIntegral.integral_of_le (had.trans hdx).le,
          setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a x) (fun t ht => image_eq_zero_of_notMem_tsupport
            (fun hh => ht ⟨(hsub hh).1,((within hh).2.trans hdx.le)⟩)),hz]
    refine ⟨ψ,hψ,.of_support_subset_isCompact isCompact_Icc hcd,?_,he⟩
    exact (closure_minimal hcd isClosed_Icc).trans (fun t ht => ⟨(hsub hc).1.trans_le ht.1,ht.2.trans_lt (hsub hd').2⟩)
  · have hφz : φ = 0 := funext fun x => image_eq_zero_of_notMem_tsupport (fun h => hn ⟨x,h⟩)
    exact ⟨0,contDiff_const,HasCompactSupport.zero,by simp,by simp [hφz]⟩

private theorem interval_integral_test {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : tsupport φ ⊆ Ioo a b) :
    (∫ x in a..b, φ x) = ∫ x, φ x := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hh => hx ⟨(h hh).1,(h hh).2.le⟩

private theorem weak_constant {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hz : HasWeakIntervalDeriv f 0 a b) :
    ∃ c : ℝ, f =ᵐ[volume.restrict (Icc a b)] (fun _ => c) := by
  let T (φ : ℝ → ℝ) := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ioo a b
  let M (φ : ℝ → ℝ) := ∫ x, φ x
  let H (φ : ℝ → ℝ) := ∫ x in a..b, f x * φ x
  have kill (φ) (hφ : T φ) (hm : M φ = 0) : H φ = 0 := by
    obtain ⟨ψ,hψ,hs,hsub,hder⟩ := test_primitive hφ.1 hφ.2.1 hφ.2.2 hm
    have h := hz ψ hψ hs hsub
    simpa [H,hder] using h
  have prop : ∃ c : ℝ, ∀ φ, T φ → H φ = c * M φ := by
    by_cases h : ∃ η, T η ∧ M η ≠ 0
    · obtain ⟨η,hη,hn⟩ := h
      refine ⟨H η / M η,fun φ hφ => ?_⟩
      let k := M φ / M η
      let ψ : ℝ → ℝ := φ - k • η
      have hψ : T ψ := ⟨hφ.1.sub (contDiff_const.smul hη.1),hφ.2.1.sub (hη.2.1.smul_left),
        (tsupport_sub ..).trans (union_subset hφ.2.2 ((tsupport_smul_subset_right (fun _ : ℝ => k) η).trans hη.2.2))⟩
      have hm : M ψ = M φ - k * M η := by
        dsimp [M,ψ]
        rw [integral_sub (hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1)
          ((hη.1.continuous.integrable_of_hasCompactSupport hη.2.1).const_mul k),integral_const_mul]
      have hh : H ψ = H φ - k * H η := by
        dsimp [H,ψ]
        simp only [mul_sub,mul_left_comm (f _)]
        rw [intervalIntegral.integral_sub (hf.mul_continuousOn hφ.1.continuous.continuousOn)
          ((hf.mul_continuousOn hη.1.continuous.continuousOn).const_mul k),intervalIntegral.integral_const_mul]
      have hm0 : M ψ = 0 := by rw [hm]; dsimp [k]; field_simp; ring
      have hz' := kill ψ hψ hm0
      rw [hh] at hz'
      dsimp [k] at hz'
      field_simp at hz' ⊢
      linarith
    · exact ⟨0,fun φ hφ => by rw [zero_mul]; exact kill φ hφ (by by_contra hi; exact h ⟨φ,hφ,hi⟩)⟩
  obtain ⟨c,hc⟩ := prop
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf
  have hi' : IntegrableOn (fun x => f x - c) (Ioo a b) :=
    (hi.sub (integrableOn_const (isCompact_Icc.measure_lt_top.ne))).mono_set Ioo_subset_Icc_self
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi'.locallyIntegrableOn (by
    intro φ hφ hs hsub
    have h := hc φ ⟨hφ,hs,hsub⟩
    have hh : (∫ x in a..b, (f x - c) * φ x) = 0 := by
      simp_rw [sub_mul]
      rw [intervalIntegral.integral_sub (hf.mul_continuousOn hφ.continuous.continuousOn)
        ((hφ.continuous.intervalIntegrable ..).const_mul c),
        intervalIntegral.integral_const_mul,interval_integral_test hab hsub]
      exact sub_eq_zero.mpr h
    rw [interval_integral_test hab ((tsupport_mul_subset_right).trans hsub)] at hh
    simpa only [smul_eq_mul,mul_comm (φ _) _] using hh)
  refine ⟨c,?_⟩
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := a) (b := b) (μ := volume))]
  exact (ae_restrict_iff' measurableSet_Ioo).mpr <| hae.mono (fun x h hx => sub_eq_zero.mp (h hx))

/-- An integrable weak derivative on a bounded interval recovers the original
function almost everywhere as a constant plus its interval primitive. -/
theorem HasWeakIntervalDeriv.eq_const_add_integral {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : HasWeakIntervalDeriv f g a b) (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) :
    ∃ c : ℝ, f =ᵐ[volume.restrict (Icc a b)] (fun x => c + ∫ t in a..x, g t) := by
  let U (x : ℝ) := ∫ t in a..x, g t
  have hu := hg.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have hd : ∀ᵐ x, x ∈ uIcc a b → deriv U x = g x :=
    hg.ae_hasDerivAt_integral.mono fun x hx hm => (hx hm a left_mem_uIcc).deriv
  have hweak : HasWeakIntervalDeriv (fun x => f x - U x) 0 a b := by
    intro φ hφ hs hsub
    obtain ⟨C,hc⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hφ (by simp)
    have hφac := hc.lipschitzOnWith.absolutelyContinuousOnInterval (a := a) (b := b)
    have hIBP := hu.integral_mul_deriv_eq_deriv_mul hφac
    have h₀ : φ a = 0 := image_eq_zero_of_notMem_tsupport (fun hh => (hsub hh).1.false)
    have h₁ : φ b = 0 := image_eq_zero_of_notMem_tsupport (fun hh => (hsub hh).2.false)
    have he : (∫ x in a..b, deriv U x * φ x) = ∫ x in a..b, g x * φ x :=
      intervalIntegral.integral_congr_ae (hd.mono fun x hx hm => by rw [hx (uIoc_subset_uIcc hm)])
    change (∫ x in a..b, U x * deriv φ x) = U b * φ b - U a * φ a - ∫ x in a..b, deriv U x * φ x at hIBP
    rw [h₀,h₁,mul_zero,mul_zero,sub_self,zero_sub,he] at hIBP
    simp_rw [sub_mul]
    have hcφ := (contDiff_infty_iff_deriv.mp hφ).2.continuous.continuousOn (s := uIcc a b)
    rw [intervalIntegral.integral_sub (hf.mul_continuousOn hcφ)
      (hu.continuousOn.intervalIntegrable.mul_continuousOn hcφ),hIBP,h φ hφ hs hsub]
    simp
  obtain ⟨c,hc⟩ := weak_constant hab (hf.sub hu.continuousOn.intervalIntegrable) hweak
  refine ⟨c,hc.mono fun x hx => ?_⟩
  change f x - U x = c at hx
  exact sub_eq_iff_eq_add.mp hx

end BoundaryMinimizers
