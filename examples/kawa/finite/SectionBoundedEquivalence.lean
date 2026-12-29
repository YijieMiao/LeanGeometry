module

public import SectionBoundedPotential

/-!
# KAWA Proposition 4.14

Tosatti, KAWA §4.3, pp. 33–34. In the direction from scalar estimates
to classes, Proposition 4.1 supplies a genuine maximal flow for each
eligible boundary class. The Kähler case is handled directly.
-/

public section
noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
set_option maxHeartbeats 1100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

/-- It is enough to assume the lower bound only when the scalar interval
ends at the maximal time. -/
theorem bounded_potential_of_maximal_estimate
    (h : ∀ (p : ↥(closedForms n X)) (hp : IsKahler p) (T : ℝ), 0 < T →
      flowTime p = ENNReal.ofReal T → ScalarPotentialLower p hp T)
    (b : ↥(closedForms n X)) (hb : IsKahler b)
    (α : ↥(closedForms n X)) (hn : IsNef n X (classOf n X α))
    (hs : ∃ r : ℝ, 0 < r ∧ classOf n X α + r • firstChernClass b hb ∈ kahlerCone n X) :
    HasBoundedPotential b α := by
  by_cases hk : classOf n X α ∈ kahlerCone n X
  · obtain ⟨β,hβ,he⟩ := hk
    exact (hasBoundedPotential_iff hb).mpr (bounded_approx_of_kahler_rep hb hβ he.symm)
  obtain ⟨p,hp,T,w,hT,hw,ha⟩ := realize_finite_endpoint hb hn hk hs
  have hm := h p hp T hT (finite_endpoint hp hw).2.1
  have hf := (isKahlerRicciFlowOn_ofReal_iff hT).mp hw.2.1
  have he : classOf n X (p - T • ricciForm p hp) = classOf n X α := by
    have hc : classOf n X (ricciForm p hp) = (2 * Real.pi) • firstChernClass p hp :=
      ricciVolume_class hp (kahlerVolume p hp)
    rw [map_sub,map_smul,hc,smul_smul,mul_comm T]
    exact ha
  exact (hasBoundedPotential_congr hp hb he).mp
    ((scalarPotentialLower_iff_endpoint hp hT hf).mp hm)

/-- The class conjecture controls the scalar equation on any finite interval,
including for arbitrary smooth compatible densities. -/
theorem scalar_estimate_of_bounded_potentials
    (h : ∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (α : ↥(closedForms n X)),
      IsNef n X (classOf n X α) →
      (∃ r : ℝ, 0 < r ∧ classOf n X α + r • firstChernClass b hb ∈ kahlerCone n X) →
      HasBoundedPotential b α)
    (p : ↥(closedForms n X)) (hp : IsKahler p) (T : ℝ) (hT : 0 < T) :
    ScalarPotentialLower p hp T := by
  unfold ScalarPotentialLower
  intro α b Ω hΩ φ hf hi he
  let w := fun t : ℝ ↦ b t + ddC n X (φ t)
  have hw : IsKahlerRicciFlow p w T :=
    (finite_flow_iff_interpolated_scalar hp hT Ω hΩ).mpr
      ⟨φ,hf,hi,fun t ht ↦ ⟨rfl,he t ht⟩⟩
  have hχ : ricciVolume Ω = -(-ricciForm p hp) := hΩ.trans (neg_neg _).symm
  obtain ⟨hn,ha⟩ := flow_endpoint_nef hp hT hw Ω hχ
  rw [smul_neg,← sub_eq_add_neg] at hn ha
  have hm : HasBoundedPotential p α :=
    h p hp α hn ⟨_,mul_pos (mul_pos zero_lt_two Real.pi_pos) hT,
      ha.symm ▸ (show classOf n X p ∈ kahlerCone n X from ⟨_,hp,rfl⟩)⟩
  exact (scalarPotentialLower_iff_endpoint hp hT hw).mpr hm Ω hΩ φ hf hi he

/-- Proposition 4.14 on a fixed manifold, universally quantified over initial
data, positive finite times, representatives and reference metrics. -/
theorem proposition_4_14 :
    (∀ (p : ↥(closedForms n X)) (hp : IsKahler p) (T : ℝ), 0 < T →
      ScalarPotentialLower p hp T) ↔
    (∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (α : ↥(closedForms n X)),
      IsNef n X (classOf n X α) →
      (∃ r : ℝ, 0 < r ∧ classOf n X α + r • firstChernClass b hb ∈ kahlerCone n X) →
      HasBoundedPotential b α) :=
  ⟨fun h ↦ bounded_potential_of_maximal_estimate (fun p hp T hT _ ↦ h p hp T hT),
    scalar_estimate_of_bounded_potentials⟩

/-- The same equivalence when Conjecture 4.12 is restricted to singular
endpoints, as in the hypothesis at the start of §4. -/
theorem proposition_4_14_maximal :
    (∀ (p : ↥(closedForms n X)) (hp : IsKahler p) (T : ℝ), 0 < T →
      flowTime p = ENNReal.ofReal T → ScalarPotentialLower p hp T) ↔
    (∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (α : ↥(closedForms n X)),
      IsNef n X (classOf n X α) →
      (∃ r : ℝ, 0 < r ∧ classOf n X α + r • firstChernClass b hb ∈ kahlerCone n X) →
      HasBoundedPotential b α) :=
  ⟨bounded_potential_of_maximal_estimate,
    fun h p hp T hT _ ↦ scalar_estimate_of_bounded_potentials h p hp T hT⟩

universe u

/-- Universal equivalence of Conjectures 4.12 and 4.13 in any universe.
All assumptions are those of the two statements on pp. 33–34. -/
theorem proposition_4_14_universal :
    (∀ (m : ℕ) (Y : Type u) [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]
      [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y] [T2Space Y] [CompactSpace Y]
      (p : ↥(closedForms m Y)) (hp : IsKahler p) (T : ℝ), 0 < T →
        ScalarPotentialLower p hp T) ↔
    (∀ (m : ℕ) (Y : Type u) [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]
      [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y] [T2Space Y] [CompactSpace Y]
      (b : ↥(closedForms m Y)) (hb : IsKahler b) (α : ↥(closedForms m Y)),
      IsNef m Y (classOf m Y α) →
      (∃ r : ℝ, 0 < r ∧ classOf m Y α + r • firstChernClass b hb ∈ kahlerCone m Y) →
      HasBoundedPotential b α) := by
  constructor
  · intro h m Y _ _ _ _ _
    exact (proposition_4_14 (n := m) (X := Y)).mp (h m Y)
  · intro h m Y _ _ _ _ _
    exact (proposition_4_14 (n := m) (X := Y)).mpr (h m Y)

end KAWA
