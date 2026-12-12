module

public import KawaQin.Noncollapse
public import LeanWorkspace.KAWA.EndpointApprox

/-! # Nef and big classes (p. 6) and the terminal volume test (p. 27) -/

public section
namespace KAWA
open Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ b a : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}

omit [T2Space X] [CompactSpace X] in
theorem h11_exists_representative (c : H11 n X) :
    ∃ a : ↥(closedForms n X), classOf n X a = c := by
  obtain ⟨a⟩ := c
  exact ⟨a, rfl⟩

/-- The top self-intersection on the quotient of real (1,1)-forms. -/
@[expose] noncomputable def topSelfIntersection (h₀ : IsKahler w₀) (c : H11 n X) : ℝ :=
  topPowerIntegral h₀ (h11_exists_representative c).choose

theorem topSelfIntersection_classOf (h₀ : IsKahler w₀) (a : ↥(closedForms n X)) :
    topSelfIntersection h₀ (classOf n X a) = topPowerIntegral h₀ a :=
  topPowerIntegral_eq_of_class_eq h₀ (h11_exists_representative _).choose_spec

theorem topSelfIntersection_independent (h₀ : IsKahler w₀) (hb : IsKahler b) :
    topSelfIntersection h₀ = topSelfIntersection hb :=
  funext fun c ↦ topPowerIntegral_independent h₀ hb (h11_exists_representative c).choose

/-- Page 6. Both conditions are imposed on cohomology classes. -/
@[expose] def IsNefAndBig (h₀ : IsKahler w₀) (c : H11 n X) : Prop :=
  IsNef n X c ∧ 0 < topSelfIntersection h₀ c

theorem isNefAndBig_independent (h₀ : IsKahler w₀) (hb : IsKahler b) :
    IsNefAndBig h₀ = IsNefAndBig hb := by
  funext c
  unfold IsNefAndBig
  rw [topSelfIntersection_independent h₀ hb]

theorem isNefAndBig_iff (h₀ : IsKahler w₀) (ha : IsNef n X (classOf n X a)) :
    IsNefAndBig h₀ (classOf n X a) ↔ 0 < topPowerIntegral h₀ a := by
  rw [IsNefAndBig, topSelfIntersection_classOf, and_iff_right ha]

theorem nef_topSelfIntersection_nonneg (h₀ : IsKahler w₀)
    {c : H11 n X} (hc : IsNef n X c) : 0 ≤ topSelfIntersection h₀ c := by
  obtain ⟨a, rfl⟩ := h11_exists_representative c
  obtain ⟨p, -, he⟩ := topPowerIntegral_polynomial h₀ a w₀
  have hs : Ioi (0 : ℝ) ⊆ {t | 0 ≤ p.eval t} := by
    intro t ht
    have hmem : classOf n X (a + t • w₀) ∈ kahlerCone n X := by
      rw [map_add]
      exact nef_add_kahler n X _ _ hc ⟨_, h₀.smul ht, rfl⟩
    change 0 ≤ p.eval t
    rw [he]
    exact topPowerIntegral_nonneg_of_mem h₀ hmem
  have h := closure_minimal hs (isClosed_le continuous_const p.continuous)
  rw [closure_Ioi] at h
  have hh : 0 ≤ p.eval 0 := h (Set.mem_Ici.mpr le_rfl)
  rwa [he, zero_smul, add_zero, ← topSelfIntersection_classOf] at hh

theorem IsKahlerRicciFlow.noncollapsed_iff_nefAndBig
    (hw : IsKahlerRicciFlow w₀ w T) (hT : 0 < T) (h₀ : IsKahler w₀) :
    (∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (ht : t ∈ Ico 0 T),
      C⁻¹ ≤ kahlerMetricVolume (hw.2.2.choose t ht)) ↔
      IsNefAndBig h₀ (classOf n X w₀ - (2 * Real.pi * T) • firstChernClass w₀ h₀) := by
  let Ω := kahlerVolume w₀ h₀
  obtain ⟨hn, he⟩ := flow_endpoint_nef h₀ hT hw Ω (neg_neg (ricciVolume Ω)).symm
  have hb := eq_sub_iff_add_eq.mpr he
  exact (hw.noncollapsed_iff_topPower_pos hT h₀ hb).trans
    ((isNefAndBig_iff h₀ hn).symm.trans (iff_of_eq (congrArg (IsNefAndBig h₀) hb)))

end KAWA
