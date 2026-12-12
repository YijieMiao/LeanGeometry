module

public import LeanWorkspace.KAWA.ApproxBarrier
public import LeanWorkspace.KAWA.BoundedPotential
public import LeanWorkspace.KAWA.FlowClass

/-! # The fixed-flow equivalence and the implication 4.13 → 4.12

The bounded approximation characterization is the definition explicitly
allowed on p. 33. No existence assertion for arbitrary initial data is used.
-/
public section
namespace KAWA
open Set
open scoped ContDiff Manifold Topology
local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
variable [IsManifold 𝓘(ℂ, V(n)) ω X]
variable [T2Space X] [CompactSpace X]
variable {T : ℝ} {w : ℝ → ↥(closedForms n X)} {w₀ χ : ↥(closedForms n X)}

theorem bounded_approx_iff_flow_lower (h₀ : IsKahler w₀) (hT : 0 < T)
    (hw : IsKahlerRicciFlow w₀ w T) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) :
    BoundedApprox w₀ (w₀ + T • χ) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, ∀ x : X, -C ≤ flowPotential hw.1 hw.2.2.choose Ω t x := by
  refine ⟨?_, bounded_approx_of_lower h₀ hT hw Ω hχ⟩
  rintro ⟨B,hB,ha⟩
  obtain ⟨C,hC,h⟩ := lower_of_bounded_approx h₀ hT Ω hχ hB ha
  exact ⟨C,hC,h w hw⟩

theorem flow_endpoint_nef (h₀ : IsKahler w₀) (hT : 0 < T)
    (hw : IsKahlerRicciFlow w₀ w T) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) :
    IsNef n X (classOf n X (w₀ + T • χ)) ∧
    classOf n X (w₀ + T • χ) + (2 * Real.pi * T) • firstChernClass w₀ h₀ = classOf n X w₀ := by
  have h := ricciVolume_class h₀ Ω
  rw [hχ, ← neg_one_smul ℝ χ, map_smul, neg_one_smul] at h
  have he : classOf n X (w₀ + T • χ) =
      classOf n X w₀ - (2 * Real.pi * T) • firstChernClass w₀ h₀ := by
    rw [map_add, map_smul, neg_eq_iff_eq_neg.mp h, smul_neg, smul_smul, mul_comm T,
      sub_eq_add_neg]
  rw [he, sub_add_cancel]
  refine ⟨?_,rfl⟩
  rcases (hw.time_le_classTime h₀).eq_or_lt with hh|hh
  · have hf := hh.symm.trans_ne ENNReal.ofReal_ne_top
    have hm := (classTime_endpoint n X w₀ h₀ _ hf).1
    rw [← hh, ENNReal.toReal_ofReal hT.le] at hm
    exact hm
  · let := moduleTopology ℝ (H11 n X)
    exact subset_closure (((classTime_spec n X w₀ h₀ _).2.1 T hT.le).mpr hh)

theorem flow_lower_of_conjecture413 (h₀ : IsKahler w₀)
    (h413 : ∀ α : ↥(closedForms n X), IsNef n X (classOf n X α) →
      (∃ r : ℝ, 0 < r ∧ classOf n X α + r • firstChernClass w₀ h₀ ∈ kahlerCone n X) →
        BoundedApprox w₀ α)
    (hT : 0 < T) (hw : IsKahlerRicciFlow w₀ w T) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, ∀ x : X, -C ≤ flowPotential hw.1 hw.2.2.choose Ω t x := by
  obtain ⟨hn,he⟩ := flow_endpoint_nef h₀ hT hw Ω hχ
  apply (bounded_approx_iff_flow_lower h₀ hT hw Ω hχ).mp
  apply h413 _ hn
  exact ⟨_, mul_pos (mul_pos zero_lt_two Real.pi_pos) hT, he.symm ▸
    (show classOf n X w₀ ∈ kahlerCone n X from ⟨w₀,h₀,rfl⟩)⟩

end KAWA
