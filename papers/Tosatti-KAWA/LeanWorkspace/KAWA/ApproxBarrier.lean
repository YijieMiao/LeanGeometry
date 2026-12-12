module

public import LeanWorkspace.KAWA.FlowSpeed
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Proposition 4.14. Bounded approximation implies a lower potential bound

Choose ε = T/t - 1 at the requested positive time t and rescale the smooth
approximant by t/T. The coefficient of the speed then vanishes at t.
-/
public section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
variable [IsManifold 𝓘(ℂ, V(n)) ω X]
variable [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯
variable {T : ℝ} {w : ℝ → ↥(closedForms n X)} {w₀ χ : ↥(closedForms n X)}


private theorem approx_test_derivative (hw : IsKahlerRicciFlow w₀ w T)
    (Ω : PositiveVolume n X) (S : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hp : IsKahler (w t)) (x : X) :
    HasDerivAt (fun s ↦ (S - s) * kahlerLog (w s) Ω x +
      flowPotential hw.1 hw.2.2.choose Ω s x + (n : ℝ) * s)
      ((S - t) * (-scalarCurvature (w t) hp x) + (n : ℝ)) t := by
  have hd := (flowPotential_deriv hw.1 hw.2.2.choose Ω (t := t) ⟨ht.1.le, ht.2⟩ x).hasDerivAt
    (Ico_mem_nhds ht.1 ht.2)
  have h := ((((hasDerivAt_id' t).const_sub S).fun_mul
    (hw.hasDerivAt_kahlerLog Ω ht hp x)).fun_add hd).fun_add
      ((hasDerivAt_id' t).const_mul (n : ℝ))
  convert h using 1
  ring

private theorem rescale_approx {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b c : E) {t : ℝ} (ht : 0 < t) (hT : 0 < T) :
    (t/T) • (a + T • b + c + (T/t - 1) • a) = a + t • b + (t/T) • c := by
  have h₁ : t/T * T = t := div_mul_cancel₀ _ hT.ne'
  have h₂ : t/T * (T/t - 1) = 1 - t/T := by
    rw [mul_sub, div_mul_div_cancel₀ hT.ne', div_self ht.ne', mul_one]
  rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, h₁, h₂]
  module

private theorem approximant_at_time (hT : 0 < T) {B : ℝ}
    (ha : ∀ ε : ℝ, 0 < ε → ∃ η : FunR, IsKahler (w₀ + T • χ + ddC n X η + ε • w₀) ∧
      ∀ x : X, |η x| ≤ B) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∃ η : FunR, IsKahler (w₀ + t • χ + ddC n X η) ∧ ∀ x : X, |η x| ≤ B := by
  obtain ⟨η,hη,hb⟩ := ha (T/t-1) (sub_pos.mpr ((one_lt_div ht.1).mpr ht.2))
  have h := div_pos ht.1 hT
  refine ⟨(t/T) • η, ?_, ?_⟩
  · rw [map_smul]
    exact (congrArg IsKahler (rescale_approx w₀ χ (ddC n X η) ht.1 hT)).mp (hη.smul h)
  intro x
  change |t/T * η x| ≤ B
  rw [abs_mul, abs_of_pos h]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hT).mpr ht.2.le)).trans (hb x)

/-- The constant is chosen before the solution, the time and the approximant. -/
theorem lower_of_bounded_approx (h₀ : IsKahler w₀) (hT : 0 < T) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) {B : ℝ} (hB : 0 < B)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ η : FunR, IsKahler (w₀ + T • χ + ddC n X η + ε • w₀) ∧
      ∀ x : X, |η x| ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
      ∀ t ∈ Ico 0 T, ∀ x : X, -C ≤ flowPotential hw.1 hw.2.2.choose Ω t x := by
  have hc : Continuous (fun x ↦ kahlerLog w₀ Ω x) := by
    rw [kahlerLog_eq h₀ Ω]
    exact (volumeLogRatio (kahlerVolume w₀ h₀) Ω).contMDiff.continuous
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  let D := T * max M 0
  let C := B + D + B + (n : ℝ) * T
  have hD : 0 ≤ D := mul_nonneg hT.le (le_max_right _ _)
  have hC : 0 < C := add_pos_of_pos_of_nonneg
    (add_pos (add_pos_of_pos_of_nonneg hB hD) hB) (by positivity)
  refine ⟨C,hC,?_⟩
  intro w hw t ht x
  let φ := flowPotential hw.1 hw.2.2.choose Ω
  have hzero (y : X) : φ 0 y = 0 := by
    unfold φ
    rw [flowPotential_zero hw.1 hw.2.2.choose Ω hT]
    rfl
  change -C ≤ φ t x
  rcases ht.1.eq_or_lt with he | hp'
  · rw [← he,hzero]
    exact neg_nonpos.mpr hC.le
  obtain ⟨η, hη, hb⟩ := approximant_at_time hT ha (show t ∈ Ioo 0 T from ⟨hp',ht.2⟩)
  let F := fun p : X × ℝ ↦ η p.1 - ((t - p.2) * kahlerLog (w p.2) Ω p.1 +
    φ p.2 p.1 + (n : ℝ) * p.2)
  have hcont : ContinuousOn F (univ ×ˢ Ico 0 T) :=
    (η.contMDiff.continuous.comp continuous_fst).continuousOn.sub
      (((((continuous_const (y := t)).sub continuous_snd).continuousOn.mul
        (hw.1.continuousOn_kahlerLog hw.2.2.choose Ω)).add
          (flowPotential_continuous hw.1 hw.2.2.choose Ω)).add
            ((continuous_const (y := (n : ℝ))).mul continuous_snd).continuousOn)
  have hi (y : X) : F (y,0) ≤ B + D := by
    simp only [F, sub_zero, hw.2.1, hzero, add_zero, mul_zero]
    have h : -kahlerLog w₀ Ω y ≤ max M 0 := by
      exact (neg_le_abs _).trans ((show |kahlerLog w₀ Ω y| ≤ M by
        simpa using hM y (mem_univ y)).trans (le_max_left _ _))
    rw [sub_eq_add_neg, ← mul_neg]
    exact add_le_add (abs_le.mp (hb y)).2 ((mul_le_mul_of_nonneg_left h ht.1).trans
      (mul_le_mul_of_nonneg_right ht.2.le (le_max_right _ _)))
  have hsub : Icc 0 t ⊆ Ico 0 T := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  suffices h : F (x,t) ≤ B + D by
    simp only [F, sub_self, zero_mul, zero_add] at h
    unfold C
    linarith only [h, (abs_le.mp (hb x)).1, mul_le_mul_of_nonneg_left ht.2.le
      (Nat.cast_nonneg (α := ℝ) n)]
  refine parabolic_maximum (f := F) (hcont.mono (prod_mono_right hsub)) hi ?_ x
    (show t ∈ Icc 0 t from ⟨ht.1, le_rfl⟩)
  intro s hs y hm
  have hs' : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hu : s ∈ Ico 0 T := ⟨hs.1.le, hs'.2⟩
  have hp := hw.2.2.choose s hu
  let ψ := volumeLogRatio (kahlerVolume (w s) hp) Ω
  have hmin : IsLocalMin (⇑((t-s) • ψ + φ s - η)) y := by
    refine Eventually.of_forall fun z ↦ ?_
    change (t-s) * ψ y + φ s y - η y ≤ (t-s) * ψ z + φ s z - η z
    have h := hm z
    simp only [F, kahlerLog_eq hp Ω] at h
    unfold ψ
    linarith only [h]
  have hL := complexLaplacian_minimum hp ((t-s) • ψ + φ s - η) hmin
  have he := heat_second hp (φ s) s (hw.potential_form Ω hχ hu) Ω hχ t y
  have htr := metricTrace_nonneg hp hη y
  refine ⟨_, ((approx_test_derivative hw Ω t hs' hp y).const_sub (η y)).hasDerivWithinAt, ?_⟩
  rw [map_sub] at hL
  rw [map_add] at htr
  change 0 ≤ complexLaplacian hp ((t-s) • ψ + φ s) y - complexLaplacian hp η y at hL
  change 0 ≤ metricTrace hp (w₀ + t • χ) y + complexLaplacian hp η y at htr
  unfold ψ at hL
  linarith only [he, hL, htr]

end KAWA
