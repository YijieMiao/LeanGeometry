module

public import LeanWorkspace.KAWA.FlowMaximal
public import LeanWorkspace.KAWA.PotentialBound

/-!
# Uniform estimates in the contradiction setup of §3.4

T is the supremum of actual solution times. Auxiliary choices are made
after the initial metric, before the solution and before any evaluation
in space or time. The estimate for a fixed background is also provided.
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


theorem IsKahlerRicciFlow.potential_form (hw : IsKahlerRicciFlow w₀ w T)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    w t = w₀ + t • χ + ddC n X (flowPotential hw.1 hw.2.2.choose Ω t) :=
  (flow_equation_iff_integral hw.1 hw.2.2.choose Ω hχ (ht.1.trans_lt ht.2)).mp
    ⟨hw.2.1, hw.2.2.choose_spec⟩ t ht

theorem flow_potential_bound {S : ℝ} (hT : 0 < T) (hTS : T < S)
    (hB : ∀ t ∈ Icc 0 S, IsKahler (w₀ + t • χ)) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
      ∀ t ∈ Ico 0 T, ∀ x : X, |flowPotential hw.1 hw.2.2.choose Ω t x| ≤ C := by
  obtain ⟨C, hC, hb⟩ := potential_bound hT hTS (fun t ht ↦ hB t ⟨ht.1, ht.2.le⟩) Ω
  refine ⟨C, hC, ?_⟩
  intro w hw
  refine hb _ (flowPotential_continuous hw.1 hw.2.2.choose Ω)
    (flowPotential_zero hw.1 hw.2.2.choose Ω hT) ?_ ?_
  · intro t ht
    have hi : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
    rw [← hw.potential_form Ω hχ hi]
    exact hw.2.2.choose t hi
  · intro t ht x
    have hi : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
    rw [← hw.potential_form Ω hχ hi]
    exact ((flowPotential_deriv hw.1 hw.2.2.choose Ω hi x).hasDerivAt
      (Ico_mem_nhds ht.1 ht.2)).hasDerivWithinAt

theorem initial_background (h₀ : IsKahler w₀) (hpos : 0 < flowTime w₀)
    (hgap : flowTime w₀ < classTime n X w₀ (firstChernClass w₀ h₀)) :
    let T := (flowTime w₀).toReal
    0 < T ∧ ∃ (S : ℝ) (χ : ↥(closedForms n X)) (Ω : PositiveVolume n X),
      T < S ∧ ENNReal.ofReal S < classTime n X w₀ (firstChernClass w₀ h₀) ∧
      (∀ t ∈ Icc 0 S, IsKahler (w₀ + t • χ)) ∧ ricciVolume Ω = -χ := by
  obtain ⟨S, _, hTS, hS'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hgap
  have hS := ENNReal.ofReal_pos.mp (hpos.trans hTS)
  have hT := ENNReal.toReal_pos hpos.ne' (ne_top_of_lt hgap)
  have hlt : (flowTime w₀).toReal < S := by
    rw [← ENNReal.ofReal_lt_ofReal_iff hS, ENNReal.ofReal_toReal (ne_top_of_lt hgap)]
    exact hTS
  obtain ⟨η, _, _, _, hB, Ω, hΩ⟩ := background_with_volume h₀ S hS hS'
  exact ⟨hT, S, S⁻¹ • (η - w₀), Ω, hlt, hS', fun t ht ↦ (hB t ht).2, hΩ⟩

/-- Lemma 3.7, with the background and constant chosen from the initial data. -/
theorem initial_potential_bound (h₀ : IsKahler w₀) (hpos : 0 < flowTime w₀)
    (hgap : flowTime w₀ < classTime n X w₀ (firstChernClass w₀ h₀)) :
    let T := (flowTime w₀).toReal
    ∃ (S : ℝ) (χ : ↥(closedForms n X)) (Ω : PositiveVolume n X) (C : ℝ),
      T < S ∧ ENNReal.ofReal S < classTime n X w₀ (firstChernClass w₀ h₀) ∧
      (∀ t ∈ Icc 0 S, IsKahler (w₀ + t • χ)) ∧ ricciVolume Ω = -χ ∧ 0 < C ∧
      ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
        ∀ t ∈ Ico 0 T, ∀ x : X, |flowPotential hw.1 hw.2.2.choose Ω t x| ≤ C := by
  obtain ⟨hT, S, χ, Ω, hTS, hS, hB, hχ⟩ := initial_background h₀ hpos hgap
  obtain ⟨C, hC, h⟩ := flow_potential_bound hT hTS hB Ω hχ
  exact ⟨S, χ, Ω, C, hTS, hS, hB, hχ, hC, h⟩

end KAWA
