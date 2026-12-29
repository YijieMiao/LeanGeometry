module

public import CTRegularTransitionCompare
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Descent of the branch comparison from principalization charts

Collins–Tosatti, arXiv:1304.5216v5, p. 17. Given a proper surjective map
and simultaneous local product expressions on its source, descend the
comparison to one neighborhood of an entire compact set of poles. The map
and the product expressions are inputs, not a resolution theorem.
-/

public section
noncomputable section

open Filter Topology Set

namespace KAWA.CT

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A common scale and neighborhood for all fibers over a compact set of poles.
The active coordinates, their number, and both sets of exponents may vary from
chart to chart. The normalized correction can vary with both point and scale. -/
theorem compare_of_principalization {π : Y → X} (hp : IsProperMap π)
    (hs : Function.Surjective π) {K : Set X} (hK : IsCompact K)
    {A B : X → WithBot ℝ} (hpole : ∀ x ∈ K, A x = ⊥)
    (hmodels : ∀ y ∈ π ⁻¹' K, ∃ (n : ℕ) (z : Fin n → Y → ℂ)
      (α β : Fin n → ℝ) (c d : ℝ) (g k : Y → ℝ),
      0 < c ∧ (∀ i, 0 < α i ∧ 0 < β i ∧ ContinuousAt (z i) y) ∧
      ContinuousAt g y ∧ ContinuousAt k y ∧
      ∀ᶠ t in 𝓝 y,
        A (π t) = poleLog c (∏ i, (‖z i t‖ ^ 2) ^ (α i)) + ↑(g t) ∧
        B (π t) = poleLog d (∏ i, (‖z i t‖ ^ 2) ^ (β i)) + ↑(k t)) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧
      ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ x ∈ U, ∀ ρ : ℝ, 0 ≤ ρ →
        A x ≤ scaledBranch ν ρ (B x) ∧ (A x < scaledBranch ν ρ (B x) ↔ A x ≠ ⊥) := by
  let S := {p : Y × ℝ | ∀ ρ : ℝ, 0 ≤ ρ →
    A (π p.1) ≤ scaledBranch p.2 ρ (B (π p.1)) ∧
      (A (π p.1) < scaledBranch p.2 ρ (B (π p.1)) ↔ A (π p.1) ≠ ⊥)}
  have hS : S ∈ 𝓝ˢ (π ⁻¹' K) ×ˢ 𝓝[>] (0 : ℝ) := by
    apply (hp.isCompact_preimage hK).mem_nhdsSet_prod_of_forall
    intro y hy
    obtain ⟨n, z, α, β, c, d, g, k, hc, hw, hg, hk, h⟩ := hmodels y hy
    have he : ∀ᶠ t in 𝓝 y,
        A (π t) = normalCrossing Finset.univ (fun i ↦ c * α i) z g t ∧
        B (π t) = normalCrossing Finset.univ (fun i ↦ d * β i) z k t := by
      filter_upwards [h] with t ht
      rw [normalCrossing_eq_log_product c (fun i _ ↦ (hw i).1),
        normalCrossing_eq_log_product d (fun i _ ↦ (hw i).2.1)]
      exact ht
    have hy' := normalCrossing_bot.mp (he.self_of_nhds.1.symm.trans (hpole _ hy))
    obtain ⟨V, hV, hcmp⟩ := normalCrossing_compare (fun i ↦ d * β i)
      (s := Finset.univ) (fun i _ ↦ mul_pos hc (hw i).1)
      (fun i _ ↦ (hw i).2.2) hy' hg hk
    refine Filter.mem_prod_iff.mpr ⟨_, Filter.inter_mem hV he, _, hcmp, ?_⟩
    rintro ⟨t, ν⟩ ⟨⟨ht, ht'⟩, hν⟩
    change ∀ ρ : ℝ, 0 ≤ ρ → A (π t) ≤ scaledBranch ν ρ (B (π t)) ∧
      (A (π t) < scaledBranch ν ρ (B (π t)) ↔ A (π t) ≠ ⊥)
    rw [ht'.1, ht'.2]
    exact hν t ht
  obtain ⟨V, hV, I, hI, hVI⟩ := Filter.mem_prod_iff.mp hS
  obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.mp (hp.isClosedMap.comap_nhdsSet_le hV)
  refine ⟨interior W, isOpen_interior, subset_interior_iff_mem_nhdsSet.mpr hW, ?_⟩
  filter_upwards [hI] with ν hν
  intro x hx
  obtain ⟨y, rfl⟩ := hs x
  exact hVI (show (y, ν) ∈ V ×ˢ I from ⟨hWV (show π y ∈ W from interior_subset hx), hν⟩)

end KAWA.CT
