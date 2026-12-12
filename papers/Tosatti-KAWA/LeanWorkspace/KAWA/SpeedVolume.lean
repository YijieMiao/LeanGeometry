module

public import LeanWorkspace.KAWA.MongeAmpere
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # The speed and volume bounds of KAWA Lemma 4.10

The exponential u of the normalized singular barrier may vanish and need
not be continuous here. Its power at a pole is zero. The logarithmic
bound is imposed only at points where the barrier is finite.
-/
public section
namespace KAWA
open Set
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T A : ℝ}

private theorem density_iff_log_bound (hb : IsKahler b) (h₀ : IsKahler w₀)
    (Ω : PositiveVolume n X) (e : Chart n X) {z : Fin n → ℂ}
    (hz : z ∈ e.val.target) {r : ℝ} (hr : 0 < r) (hA : 0 < A) :
    A⁻¹ * r ^ A * (kahlerVolume w₀ h₀).density e z ≤ (kahlerVolume b hb).density e z ↔
      A * Real.log r - Real.log A ≤ kahlerLog b Ω (e.val.symm z) -
        kahlerLog w₀ Ω (e.val.symm z) := by
  have hp := (kahlerVolume b hb).positive e z hz
  have hq := (kahlerVolume w₀ h₀).positive e z hz
  have hΩ := Ω.positive e z hz
  have h₁ := inv_pos.mpr hA
  have h₂ := Real.rpow_pos_of_pos hr A
  rw [← Real.log_le_log_iff (mul_pos (mul_pos h₁ h₂) hq) hp,
    Real.log_mul (mul_pos h₁ h₂).ne' hq.ne', Real.log_mul h₁.ne' h₂.ne',
    Real.log_inv, Real.log_rpow hr, kahlerLog_eq hb Ω, kahlerLog_eq h₀ Ω,
    volumeLogRatio_chart _ _ e hz, volumeLogRatio_chart _ _ e hz,
    Real.log_div hp.ne' hΩ.ne', Real.log_div hq.ne' hΩ.ne']
  constructor <;> intro h <;> linarith only [h]

/-- One enlarged constant converts either estimate into the other, uniformly
in the comparison metric and the barrier value. At r = 0 only the density
inequality has content, and it holds by positivity of b. -/
theorem speed_volume_constants (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) (hA : 0 < A) :
    ∃ C : ℝ, A ≤ C ∧ ∀ (b : ↥(closedForms n X)) (hb : IsKahler b),
      ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        ((0 < r → A * Real.log r - A ≤ kahlerLog b Ω (e.val.symm z)) →
          C⁻¹ * r ^ C * (kahlerVolume w₀ h₀).density e z ≤ (kahlerVolume b hb).density e z) ∧
        (A⁻¹ * r ^ A * (kahlerVolume w₀ h₀).density e z ≤ (kahlerVolume b hb).density e z →
          0 < r → C * Real.log r - C ≤ kahlerLog b Ω (e.val.symm z)) := by
  have hcont : Continuous (kahlerLog w₀ Ω) := by
    rw [kahlerLog_eq h₀ Ω]
    exact (volumeLogRatio (kahlerVolume w₀ h₀) Ω).contMDiff.continuous
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  let C := max A (max (Real.exp (A + M)) (Real.log A + M))
  have hAC : A ≤ C := le_max_left _ _
  have hC := hA.trans_le hAC
  have h₁ : A + M ≤ Real.log C :=
    (Real.le_log_iff_exp_le hC).mpr ((le_max_left _ _).trans (le_max_right _ _))
  have h₂ : Real.log A + M ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hAC,?_⟩
  intro b hb e z hz r hr hr'
  have hm : |kahlerLog w₀ Ω (e.val.symm z)| ≤ M := by
    simpa only [Real.norm_eq_abs] using hM (e.val.symm z) (mem_univ _)
  have hmul := mul_le_mul_of_nonpos_right hAC (Real.log_nonpos hr hr')
  constructor
  · intro ha
    rcases hr.eq_or_lt with he|hp
    · rw [← he, Real.zero_rpow hC.ne', mul_zero, zero_mul]
      exact ((kahlerVolume b hb).positive e z hz).le
    apply (density_iff_log_bound hb h₀ Ω e hz hp hC).mpr
    linarith only [h₁, hmul, (abs_le.mp hm).2, ha hp]
  · intro ha hp
    have h := (density_iff_log_bound hb h₀ Ω e hz hp hA).mp ha
    linarith only [h₂, hmul, (abs_le.mp hm).1, h]

/-- The two estimates of Lemma 4.10 for arbitrary fixed reference volume.
The density inequality is valid in every chart, including at every pole. -/
theorem speed_lower_iff_volume_lower (hw : IsKahlerRicciFlow w₀ w T) (h₀ : IsKahler w₀)
    (Ω : PositiveVolume n X) (u : X → ℝ) (hu : ∀ x, 0 ≤ u x) (hu' : ∀ x, u x ≤ 1) :
    (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, ∀ x : X, 0 < u x →
      C * Real.log (u x) - C ≤ kahlerLog (w t) Ω x) ↔
    (∃ C : ℝ, 0 < C ∧ ∀ t (ht : t ∈ Ico 0 T), ∀ (e : Chart n X) z, z ∈ e.val.target →
      C⁻¹ * u (e.val.symm z) ^ C * (kahlerVolume w₀ h₀).density e z ≤
        (kahlerVolume (w t) (hw.2.2.choose t ht)).density e z) := by
  constructor
  · rintro ⟨A,hA,h⟩
    obtain ⟨C,hC,hconv⟩ := speed_volume_constants h₀ Ω hA
    refine ⟨C,hA.trans_le hC,?_⟩
    intro t ht e z hz
    exact (hconv _ (hw.2.2.choose t ht) e z hz _ (hu _) (hu' _)).1 (h t ht _)
  · rintro ⟨A,hA,h⟩
    obtain ⟨C,hC,hconv⟩ := speed_volume_constants h₀ Ω hA
    refine ⟨C,hA.trans_le hC,?_⟩
    intro t ht x hx
    let e : Chart n X := ⟨chartAt (Fin n → ℂ) x, chart_mem_atlas _ _⟩
    have hxe : x ∈ e.val.source := mem_chart_source _ _
    have hz := e.val.map_source hxe
    have hvol := h t ht e _ hz
    rw [e.val.left_inv hxe] at hvol
    have hl := (hconv _ (hw.2.2.choose t ht) e _ hz _ (hu x) (hu' x)).2 hvol hx
    rwa [e.val.left_inv hxe] at hl

/-- The same equivalence using the actual time derivative of the normalized
potential, including the right derivative at zero. -/
theorem potential_speed_lower_iff_volume_lower (hw : IsKahlerRicciFlow w₀ w T) (h₀ : IsKahler w₀)
    (Ω : PositiveVolume n X) (u : X → ℝ) (hu : ∀ x, 0 ≤ u x) (hu' : ∀ x, u x ≤ 1) :
    (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, ∀ x : X, 0 < u x →
      C * Real.log (u x) - C ≤ derivWithin (fun s ↦ flowPotential hw.1 hw.2.2.choose Ω s x) (Ico 0 T) t) ↔
    (∃ C : ℝ, 0 < C ∧ ∀ t (ht : t ∈ Ico 0 T), ∀ (e : Chart n X) z, z ∈ e.val.target →
      C⁻¹ * u (e.val.symm z) ^ C * (kahlerVolume w₀ h₀).density e z ≤
        (kahlerVolume (w t) (hw.2.2.choose t ht)).density e z) := by
  rw [← speed_lower_iff_volume_lower hw h₀ Ω u hu hu']
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun t ↦ forall_congr' fun ht ↦ forall_congr' fun x ↦ ?_
  rw [(flowPotential_deriv hw.1 hw.2.2.choose Ω ht x).derivWithin (uniqueDiffOn_Ico _ _ t ht)]

end KAWA
