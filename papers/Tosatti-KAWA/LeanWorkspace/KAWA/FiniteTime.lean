module

public import LeanWorkspace.KAWA.ScalarEvolution
public import LeanWorkspace.KAWA.MongeAmpere
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # KAWA Lemma 4.6, without any positivity condition on the background -/

public section
namespace KAWA
open Set
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
variable [IsManifold 𝓘(ℂ, V(n)) ω X]
variable [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯
variable {T t : ℝ} {w : ℝ → ↥(closedForms n X)} {w₀ : ↥(closedForms n X)}

private theorem upper_of_derivative {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ s ∈ Ico 0 T, ∃ d ≤ C, HasDerivWithinAt f d (Ico 0 T) s)
    (ht : t ∈ Ico 0 T) : f t ≤ f 0 + C * T := by
  rcases ht.1.eq_or_lt with he | hp
  · rw [← he]
    exact le_add_of_nonneg_right (mul_nonneg hC (ht.1.trans ht.2.le))
  have hc : ContinuousOn f (Icc 0 t) := by
    intro s hs
    obtain ⟨_,_,hd'⟩ := hd s ⟨hs.1, hs.2.trans_lt ht.2⟩
    exact hd'.continuousWithinAt.mono fun _ h ↦ ⟨h.1, h.2.trans_lt ht.2⟩
  have hi : ∀ s ∈ Ioo 0 t, ∃ d ≤ C, HasDerivAt f d s := by
    intro s hs
    obtain ⟨d,hd₀,hd'⟩ := hd s ⟨hs.1.le, hs.2.trans ht.2⟩
    exact ⟨d, hd₀, hd'.hasDerivAt (Ico_mem_nhds hs.1 (hs.2.trans ht.2))⟩
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope f hp hc
    (fun s hs ↦ (hi s hs).choose_spec.2.differentiableAt.differentiableWithinAt)
  obtain ⟨d,hc',hd'⟩ := hi s hs
  rw [hd'.deriv, sub_zero] at he
  have h := (div_le_iff₀ hp).mp (he ▸ hc' : (f t - f 0) / t ≤ C)
  exact (sub_le_iff_le_add'.mp h).trans (add_le_add_right (mul_le_mul_of_nonneg_left ht.2.le hC) _)

/-- One constant for every flow and every normalized potential on the given
finite interval. The reference volume is arbitrary and fixed. -/
theorem finite_time_upper (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlow w₀ w T →
      ∀ φ : ℝ → FunR, φ 0 = 0 →
      (∀ s ∈ Ico 0 T, ∀ x : X, HasDerivWithinAt (fun r ↦ φ r x)
        (kahlerLog (w s) Ω x) (Ico 0 T) s) →
      ∀ t ∈ Ico 0 T, ∀ x : X, φ t x ≤ C ∧
        derivWithin (fun r ↦ φ r x) (Ico 0 T) t ≤ C := by
  obtain ⟨A,hA,ha,_⟩ := initial_scalar_bound h₀
  have hc : Continuous (fun x ↦ kahlerLog w₀ Ω x) := by
    rw [kahlerLog_eq h₀ Ω]
    exact (volumeLogRatio (kahlerVolume w₀ h₀) Ω).contMDiff.continuous
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  let B := max M 1 + A * T
  have hB : 0 < B := add_pos (zero_lt_one.trans_le (le_max_right _ _)) (mul_pos hA hT)
  refine ⟨max (B * T) B, hB.trans_le (le_max_right _ _), ?_⟩
  intro w hw φ h0 hd t ht x
  have hR := (isCompact_range (scalarCurvature w₀ h₀).contMDiff.continuous).bddBelow
  have hv (s : ℝ) (hs : s ∈ Ico 0 T) : kahlerLog (w s) Ω x ≤ B := by
    have hi : kahlerLog (w 0) Ω x ≤ max M 1 := by
      rw [hw.2.1]
      exact ((le_abs_self _).trans (by simpa using hM x (mem_univ x))).trans (le_max_left _ _)
    refine (upper_of_derivative (f := fun r ↦ kahlerLog (w r) Ω x) hA.le ?_ hs).trans
      (add_le_add_left hi _)
    intro r hr
    have hp := hw.2.2.choose r hr
    exact ⟨_, neg_le.mpr (hw.scalar_lower h₀ (fun y ↦ ha.trans (ciInf_le hR y)) hr hp x),
      hw.hasDerivWithinAt_kahlerLog Ω hr hp x⟩
  constructor
  · have h := upper_of_derivative (f := fun r ↦ φ r x) hB.le
      (fun s hs ↦ ⟨_, hv s hs, hd s hs x⟩) ht
    rw [h0, show (0 : FunR) x = 0 from rfl, zero_add] at h
    exact h.trans (le_max_left _ _)
  · rw [(hd t ht x).derivWithin (uniqueDiffOn_Ico 0 T t ht)]
    exact (hv t ht).trans (le_max_right _ _)

/-- The local scalar curvature hypothesis is only used at the spatial point
under consideration. No boundary condition on U is needed for these bounds. -/
theorem local_potential_speed_of_scalar_upper (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) (hT : 0 < T) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T)
      (U : Set X), (∀ x ∈ U, ∀ s (hs : s ∈ Ico 0 T),
        scalarCurvature (w s) (hw.2.2.choose s hs) x ≤ A) →
      ∀ t ∈ Ico 0 T, ∀ x ∈ U, |flowPotential hw.1 hw.2.2.choose Ω t x| +
        |derivWithin (fun r ↦ flowPotential hw.1 hw.2.2.choose Ω r x) (Ico 0 T) t| ≤ C := by
  obtain ⟨D,hD,hd⟩ := finite_time_upper h₀ Ω hT
  have hc : Continuous (fun x ↦ kahlerLog w₀ Ω x) := by
    rw [kahlerLog_eq h₀ Ω]
    exact (volumeLogRatio (kahlerVolume w₀ h₀) Ω).contMDiff.continuous
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  let B := max M 1 + max A 0 * T
  have hB : 0 < B := add_pos_of_pos_of_nonneg
    (zero_lt_one.trans_le (le_max_right _ _)) (mul_nonneg (le_max_right _ _) hT.le)
  refine ⟨max (B*T) D + max B D, add_pos (hD.trans_le (le_max_right _ _))
    (hD.trans_le (le_max_right _ _)), ?_⟩
  intro w hw U hU t ht x hx
  have h0 := flowPotential_zero hw.1 hw.2.2.choose Ω hT
  have hφ {s : ℝ} (hs : s ∈ Ico 0 T) (y : X) := flowPotential_deriv hw.1 hw.2.2.choose Ω hs y
  have hup := hd w hw _ h0 (fun _ hs ↦ hφ hs) t ht x
  have hv (s : ℝ) (hs : s ∈ Ico 0 T) : -kahlerLog (w s) Ω x ≤ B := by
    have hi : -kahlerLog (w 0) Ω x ≤ max M 1 := by
      rw [hw.2.1]
      exact ((neg_le_abs _).trans (by simpa using hM x (mem_univ x))).trans (le_max_left _ _)
    refine (upper_of_derivative (f := fun r ↦ -kahlerLog (w r) Ω x) (le_max_right A 0) ?_ hs).trans
      (add_le_add_left hi _)
    intro r hr
    have hh := (hw.hasDerivWithinAt_kahlerLog Ω hr (hw.2.2.choose r hr) x).neg
    rw [neg_neg] at hh
    exact ⟨_, (hU x hx r hr).trans (le_max_left _ _), hh⟩
  have h := upper_of_derivative (f := fun r ↦ -flowPotential hw.1 hw.2.2.choose Ω r x)
    hB.le (fun s hs ↦ ⟨_, hv s hs, (hφ hs x).neg⟩) ht
  rw [h0, show (0 : FunR) x = 0 from rfl, neg_zero, zero_add] at h
  refine add_le_add (abs_le.mpr ⟨neg_le.mp (h.trans (le_max_left _ _)),
    hup.1.trans (le_max_right _ _)⟩)
    (abs_le.mpr ⟨?_, hup.2.trans (le_max_right _ _)⟩)
  rw [(hφ ht x).derivWithin (uniqueDiffOn_Ico 0 T t ht)]
  exact neg_le.mp ((hv t ht).trans (le_max_left _ _))

end KAWA
