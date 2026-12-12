module

public import LeanWorkspace.KAWA.SpeedBarrier
public import LeanWorkspace.KAWA.FlowEvolution
public import LeanWorkspace.KAWA.MetricTracePositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# KAWA §3.4, Lemma 3.8. Uniform bound on the time derivative

Use the same heat identity twice. At S greater than the lifespan it gives
the lower bound in the notes. At a negative comparison time r with positive
affine background it gives the upper bound. Only the affine background,
never the solution, is evaluated before time zero.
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


private theorem speed_test_derivative (hw : IsKahlerRicciFlow w₀ w T)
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

theorem speed_comparison (hT : 0 < T) (S : ℝ) (hB : IsKahler (w₀ + S • χ))
    (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
      ∀ t ∈ Ico 0 T, ∀ x : X,
        -((S-t) * kahlerLog (w t) Ω x +
          (flowPotential hw.1 hw.2.2.choose Ω t x + (n : ℝ) * t)) ≤ M := by
  have hc : Continuous (fun x ↦ -(S * kahlerLog w₀ Ω x)) := by
    rw [kahlerLog_eq h₀ Ω]
    exact (continuous_const.mul (volumeLogRatio (kahlerVolume w₀ h₀) Ω).contMDiff.continuous).neg
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro w hw t ht x
  let φ := flowPotential hw.1 hw.2.2.choose Ω
  let F := fun p : X × ℝ ↦ -((S - p.2) * kahlerLog (w p.2) Ω p.1 +
    φ p.2 p.1 + (n : ℝ) * p.2)
  have hcont : ContinuousOn F (univ ×ˢ Ico 0 T) :=
    (((((continuous_const (y := S)).sub continuous_snd).continuousOn.mul
      (hw.1.continuousOn_kahlerLog hw.2.2.choose Ω)).add
        (flowPotential_continuous hw.1 hw.2.2.choose Ω)).add
          ((continuous_const (y := (n : ℝ))).mul continuous_snd).continuousOn).neg
  have hi (y : X) : F (y,0) ≤ max M 0 := by
    have hzero : φ 0 y = 0 := by
      unfold φ
      rw [flowPotential_zero hw.1 hw.2.2.choose Ω hT]
      rfl
    simp only [F, sub_zero, hw.2.1, hzero, add_zero, mul_zero]
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    exact (hM y (mem_univ y)).trans (le_max_left _ _)
  rw [← add_assoc]
  have hsub : Icc 0 t ⊆ Ico 0 T := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  refine parabolic_maximum (f := F) (hcont.mono (prod_mono_right hsub)) hi ?_ x
    (show t ∈ Icc 0 t from ⟨ht.1, le_rfl⟩)
  intro s hs y hm
  have hs' : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hu : s ∈ Ico 0 T := ⟨hs.1.le, hs'.2⟩
  have hp := hw.2.2.choose s hu
  let ψ := volumeLogRatio (kahlerVolume (w s) hp) Ω
  have hmin : IsLocalMin (⇑((S-s) • ψ + φ s)) y := by
    refine Eventually.of_forall fun z ↦ ?_
    change (S-s) * ψ y + φ s y ≤ (S-s) * ψ z + φ s z
    have h := hm z
    simp only [F, kahlerLog_eq hp Ω, neg_le_neg_iff, add_le_add_iff_right] at h
    exact h
  have hL := complexLaplacian_minimum hp ((S-s) • ψ + φ s) hmin
  have he := heat_second hp (φ s) s (hw.potential_form Ω hχ hu) Ω hχ S y
  have htr := metricTrace_nonneg hp hB y
  refine ⟨_, (speed_test_derivative hw Ω S hs' hp y).neg.hasDerivWithinAt, ?_⟩
  exact neg_nonpos.mpr (le_trans hL (sub_nonneg.mp (he.symm ▸ htr)))

theorem flow_speed_bound {S : ℝ} (hT : 0 < T) (hTS : T < S)
    (hB : ∀ t ∈ Icc 0 S, IsKahler (w₀ + t • χ)) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)) (_hw : IsKahlerRicciFlow w₀ w T),
      ∀ t ∈ Ico 0 T, ∀ x : X, |kahlerLog (w t) Ω x| ≤ C := by
  have hS := hT.trans hTS
  have h₀ := hB 0 ⟨le_rfl, hS.le⟩
  rw [zero_smul, add_zero] at h₀
  obtain ⟨r, hr, hR⟩ := negative_background_time h₀ χ
  obtain ⟨M,hM,hl⟩ := speed_comparison hT S (hB S ⟨hS.le,le_rfl⟩) h₀ Ω hχ
  obtain ⟨N,hN,hu⟩ := speed_comparison hT r hR h₀ Ω hχ
  obtain ⟨B,hp,hφ⟩ := flow_potential_bound hT hTS hB Ω hχ
  let A := B + (n : ℝ) * T
  have hA : 0 < A := add_pos_of_pos_of_nonneg hp (mul_nonneg (Nat.cast_nonneg _) hT.le)
  refine ⟨max ((M + A) / (S - T)) ((N + A) / (-r)),
    lt_max_of_lt_left (div_pos (add_pos_of_nonneg_of_pos hM hA) (sub_pos.mpr hTS)), ?_⟩
  intro w hw t ht x
  exact speed_bound_of_barriers hr hTS ht hM hN hA
    (add_le_add (le_trans (le_abs_self _) (hφ w hw t ht x))
      (mul_le_mul_of_nonneg_left ht.2.le (Nat.cast_nonneg _))) (hl w hw t ht x) (hu w hw t ht x)

/-- The derivative is the right derivative at the initial endpoint. -/
theorem initial_speed_bound (h₀ : IsKahler w₀) (hpos : 0 < flowTime w₀)
    (hgap : flowTime w₀ < classTime n X w₀ (firstChernClass w₀ h₀)) :
    let T := (flowTime w₀).toReal
    ∃ (S : ℝ) (χ : ↥(closedForms n X)) (Ω : PositiveVolume n X) (C : ℝ),
      T < S ∧ ENNReal.ofReal S < classTime n X w₀ (firstChernClass w₀ h₀) ∧
      (∀ t ∈ Icc 0 S, IsKahler (w₀ + t • χ)) ∧ ricciVolume Ω = -χ ∧ 0 < C ∧
      ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
        ∀ t ∈ Ico 0 T, ∀ x : X, |derivWithin (fun s ↦ flowPotential hw.1 hw.2.2.choose Ω s x) (Ico 0 T) t| ≤ C := by
  obtain ⟨hT, S, χ, Ω, hTS, hS, hB, hχ⟩ := initial_background h₀ hpos hgap
  obtain ⟨C, hC, h⟩ := flow_speed_bound hT hTS hB Ω hχ
  refine ⟨S, χ, Ω, C, hTS, hS, hB, hχ, hC, ?_⟩
  intro w hw t ht x
  rw [(flowPotential_deriv hw.1 hw.2.2.choose Ω ht x).derivWithin (uniqueDiffOn_Ico _ _ t ht)]
  exact h w hw t ht x

end KAWA
