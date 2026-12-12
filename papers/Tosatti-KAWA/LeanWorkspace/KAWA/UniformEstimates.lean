module

public import LeanWorkspace.KAWA.FlowSpeed

/-! # KAWA Lemmas 3.7 and 3.8 on the same background, with spatial suprema -/

public section
namespace KAWA
open Set
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
variable [IsManifold 𝓘(ℂ, V(n)) ω X]
variable [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯
variable {T : ℝ} {w : ℝ → ↥(closedForms n X)} {w₀ χ : ↥(closedForms n X)}

/-- One choice of background, fixed normalization, and one common constant.
Taking the real supremum also permits the empty-space convention. -/
theorem uniform_potential_and_speed (h₀ : IsKahler w₀) (hpos : 0 < flowTime w₀)
    (hgap : flowTime w₀ < classTime n X w₀ (firstChernClass w₀ h₀)) :
    let T := (flowTime w₀).toReal
    ∃ (S : ℝ) (χ : ↥(closedForms n X)) (Ω : PositiveVolume n X) (C : ℝ),
      T < S ∧ ENNReal.ofReal S < classTime n X w₀ (firstChernClass w₀ h₀) ∧
      (∀ t ∈ Icc 0 S, IsKahler (w₀ + t • χ)) ∧ ricciVolume Ω = -χ ∧ 0 < C ∧
      ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
        ∀ t ∈ Ico 0 T,
          (⨆ x : X, |flowPotential hw.1 hw.2.2.choose Ω t x|) ≤ C ∧
          (⨆ x : X, |derivWithin (fun s ↦ flowPotential hw.1 hw.2.2.choose Ω s x)
            (Ico 0 T) t|) ≤ C := by
  obtain ⟨hT, S, χ, Ω, hTS, hS, hB, hχ⟩ := initial_background h₀ hpos hgap
  obtain ⟨C, hC, hc⟩ := flow_potential_bound hT hTS hB Ω hχ
  obtain ⟨D, _, hd⟩ := flow_speed_bound hT hTS hB Ω hχ
  have hCD : 0 < max C D := hC.trans_le (le_max_left _ _)
  refine ⟨S, χ, Ω, max C D, hTS, hS, hB, hχ, hCD, ?_⟩
  intro w hw t ht
  refine ⟨Real.iSup_le (fun x ↦ (hc w hw t ht x).trans (le_max_left _ _)) hCD.le,
    Real.iSup_le (fun x ↦ ?_) hCD.le⟩
  rw [(flowPotential_deriv hw.1 hw.2.2.choose Ω ht x).derivWithin (uniqueDiffOn_Ico _ _ t ht)]
  exact (hd w hw t ht x).trans (le_max_right _ _)

/-- The exponential volume bounds used before the spectral argument of §3.4. -/
theorem flow_volume_bounds {S : ℝ} (hT : 0 < T) (hTS : T < S)
    (hB : ∀ t ∈ Icc 0 S, IsKahler (w₀ + t • χ)) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
      ∀ t (ht : t ∈ Ico 0 T), ∀ (e : Chart n X) z, z ∈ e.val.target →
        C⁻¹ * Ω.density e z ≤ (kahlerVolume (w t) (hw.2.2.choose t ht)).density e z ∧
        (kahlerVolume (w t) (hw.2.2.choose t ht)).density e z ≤ C * Ω.density e z := by
  obtain ⟨C, hC, hc⟩ := flow_speed_bound hT hTS hB Ω hχ
  refine ⟨Real.exp C, Real.one_le_exp hC.le, ?_⟩
  intro w hw t ht e z hz
  have hp := hw.2.2.choose t ht
  have hΩ := Ω.positive e z hz
  have h := hc w hw t ht (e.val.symm z)
  rw [kahlerLog_eq hp Ω, volumeLogRatio_chart _ _ e hz, abs_le] at h
  have hq := div_pos ((kahlerVolume (w t) hp).positive e z hz) hΩ
  rw [← Real.exp_neg]
  exact ⟨(le_div_iff₀ hΩ).mp ((Real.le_log_iff_exp_le hq).mp h.1),
    (div_le_iff₀ hΩ).mp ((Real.log_le_iff_le_exp hq).mp h.2)⟩

end KAWA
