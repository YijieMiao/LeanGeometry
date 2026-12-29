module

public import RuledLevi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Integrals of the two quadratic density terms on the blowup chart

On the chart with homogeneous coordinates [1:z:w], the fiber variable w
runs through the complex plane. Integrating each nonnegative term in w
gives a multiple of the projective line density in z. The final formula
applies to arbitrary real coefficients, including mixed signs.
-/

public section
noncomputable section
namespace KAWA.Ruled
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
local notation "E" => EuclideanSpace ℂ (Fin 2)
set_option maxHeartbeats 1400000

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

private def splitCoords : E ≃ₗᵢ[ℝ] WithLp 2 (ℂ × ℂ) where
  toFun x := WithLp.toLp 2 (x 0,x 1)
  invFun p := WithLp.toLp 2 ![p.fst,p.snd]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [WithLp.prod_norm_eq_of_L2,EuclideanSpace.norm_eq,Fin.sum_univ_two]
    rfl

private theorem integral_pair (f : ℂ × ℂ → ℝ) :
    (∫ z : E, f (z 0,z 1)) = ∫ p, f p ∂(volume.prod volume) := by
  have h : MeasurePreserving splitCoords.toMeasurableEquiv := splitCoords.measurePreserving
  exact (h.integral_comp' (fun y ↦ f y.ofLp)).trans
    ((WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℂ ℂ).integral_comp' f)

private theorem radial_line (k : ℕ) (c : ℝ) (hc : 0 < c) :
    (∫ r : ℝ in Ioi 0, r * (1 / (c + r ^ 2) ^ (k + 2))) =
      1 / (2 * (k + 1 : ℝ) * c ^ (k + 1)) := by
  let g : ℝ → ℝ := fun r ↦ -((c + r ^ 2) ^ (k+1))⁻¹ / (2 * (k + 1 : ℝ))
  have hd (r : ℝ) (_ : r ∈ Ici 0) :
      HasDerivAt g (r * (1 / (c + r ^ 2) ^ (k + 2))) r := by
    have h := (((hasDerivAt_id' r).pow 2).const_add c).pow (k + 1)
    have h' := ((h.inv (by dsimp; positivity)).neg).div_const (2 * (k + 1 : ℝ))
    convert h' using 1
    simp only [Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat, Nat.reduceSub,
      pow_one,mul_one,pow_succ _ k,pow_succ _ (k + 1)]
    field_simp
  have ht : Tendsto g atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℝ ↦ c + r ^ 2) atTop atTop :=
      tendsto_atTop_mono (f := fun r : ℝ ↦ r ^ 2)
        (fun _ ↦ le_add_of_nonneg_left hc.le) (tendsto_pow_atTop two_ne_zero)
    have h' := (tendsto_pow_atTop (Nat.succ_ne_zero k)).comp h
    simpa [Function.comp_def] using (h'.inv_tendsto_atTop.neg.div_const (2 * (k + 1 : ℝ)))
  have hs := integral_Ioi_of_hasDerivAt_of_nonneg'
    (g' := fun r ↦ r * (1 / (c + r ^ 2) ^ (k + 2))) hd
    (fun r hr ↦ mul_nonneg (le_of_lt hr) (by positivity)) ht
  rw [hs]
  simp [g]
  field_simp

private theorem plane (k : ℕ) (c : ℝ) (hc : 0 < c) :
    (∫ w : ℂ, 1 / (c + ‖w‖ ^ 2) ^ (k + 2)) =
      Real.pi / ((k + 1 : ℝ) * c ^ (k + 1)) := by
  have hu : (volume : Measure ℂ).real (Metric.ball 0 1) = Real.pi := by
    rw [measureReal_def,InnerProductSpace.volume_ball_of_dim_even (k := 1)
      Complex.finrank_real_complex]
    simp [Real.pi_pos.le]
  have hi := integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun r : ℝ ↦ 1 / (c + r ^ 2) ^ (k + 2))
  rw [hi,Complex.finrank_real_complex,hu]
  simp only [show (2:ℕ) - 1 = 1 by decide, pow_one, smul_eq_mul, radial_line k c hc, two_smul]
  field_simp
  ring


private theorem integral_term (f : ℂ × ℂ → ℝ) (hf : Continuous f)
    (hp : ∀ p, 0 ≤ f p) (a : ℝ) (ha : 0 < a)
    (hi : ∀ z : ℂ, (∫ w : ℂ, f (z,w)) = a * (1 / (1 + ‖z‖ ^ 2) ^ 2)) :
    Integrable f (volume.prod volume) ∧
      (∫ p, f p ∂(volume.prod volume)) = a * Real.pi := by
  have he : (∫ z : ℂ, a * (1 / (1 + ‖z‖ ^ 2) ^ 2)) = a * Real.pi := by
    rw [integral_const_mul,plane 0 1 zero_lt_one]
    norm_num
  have hm : Integrable f (volume.prod volume) := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards with z
      by_contra h
      have hx := hi z
      rw [integral_undef h] at hx
      exact (ne_of_lt (by positivity)) hx
    · have hnorm : ∀ z w, ‖f (z,w)‖ = f (z,w) :=
        fun z w ↦ (Real.norm_eq_abs _).trans (abs_of_nonneg (hp _))
      simp_rw [hnorm,hi]
      by_contra h
      rw [integral_undef h] at he
      exact (ne_of_lt (by positivity)) he
  refine ⟨hm,?_⟩
  rw [integral_prod f hm]
  simp_rw [hi]
  exact he

private def cube (p : ℂ × ℂ) : ℝ :=
  1 / (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ^ 3

private def mixed (p : ℂ × ℂ) : ℝ :=
  1 / ((1 + ‖p.1‖ ^ 2) * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ^ 2)

private theorem cube_integral :
    Integrable cube (volume.prod volume) ∧
      (∫ p, cube p ∂(volume.prod volume)) = (Real.pi / 2) * Real.pi := by
  refine integral_term cube (by unfold cube; fun_prop (disch := intro x; positivity))
    (fun p ↦ by unfold cube; positivity) _ (by positivity) ?_
  intro z
  unfold cube
  rw [plane 1 (1 + ‖z‖ ^ 2) (by positivity)]
  norm_num
  field_simp

private theorem mixed_integral :
    Integrable mixed (volume.prod volume) ∧
      (∫ p, mixed p ∂(volume.prod volume)) = Real.pi * Real.pi := by
  refine integral_term mixed (by unfold mixed; fun_prop (disch := intro x; positivity))
    (fun p ↦ by unfold mixed; positivity) _ (by positivity) ?_
  intro z
  have he (w : ℂ) : mixed (z,w) =
      (1 / (1 + ‖z‖ ^ 2)) * (1 / (1 + ‖z‖ ^ 2 + ‖w‖ ^ 2) ^ 2) := by
    unfold mixed
    simp [mul_comm]
  simp_rw [he]
  rw [integral_const_mul,plane 0 (1 + ‖z‖ ^ 2) (by positivity)]
  norm_num
  field_simp

/-- The affine integral of the determinant for the ambient and base weights.
Multiplication by eight restores the real volume coefficient of the top power. -/
theorem radial_integral (r s : ℝ) :
    letI : MeasurableSpace E := borel E
    letI : BorelSpace E := ⟨rfl⟩
    (∫ z : E, r ^ 2 * (1 / ambientD true z.ofLp ^ 3) +
      r * s / (baseD z.ofLp * ambientD true z.ofLp ^ 2)) =
      Real.pi ^ 2 / 2 * (r ^ 2 + 2 * r * s) := by
  have hc := cube_integral
  have hm := mixed_integral
  have hd (z : E) :
      r ^ 2 * (1 / ambientD true z.ofLp ^ 3) +
        r * s / (baseD z.ofLp * ambientD true z.ofLp ^ 2) =
      r ^ 2 * cube (z 0,z 1) + (r * s) * mixed (z 0,z 1) := by
    rw [mixed,← mul_div_assoc (r * s),mul_one]
    rfl
  simp_rw [hd]
  refine Eq.trans (integral_pair (fun p ↦ r ^ 2 * cube p + (r*s) * mixed p)) ?_
  rw [integral_add (hc.1.const_mul _) (hm.1.const_mul _),integral_const_mul,
    integral_const_mul,hc.2,hm.2]
  ring

end KAWA.Ruled
