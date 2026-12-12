module

public import LeanWorkspace.KAWA.FlowEquation
import LeanWorkspace.KAWA.FlowUniqueness

/-! # Necessary cohomological conditions for the Kähler–Ricci flow (KAWA §3.1)

The first Chern class and Ricci form use the log-determinant presentation.
The class formula follows from integrating the metric equation on finite
subintervals. No existence up to the supremum in (3.1) is assumed.
-/

public section

namespace KAWA

open Set Filter
open scoped Manifold ContDiff ENNReal Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w v : ℝ → ↥(closedForms n X)} {S T : ℝ} {τ : ℝ≥0∞}

/-- Corollary 3.2 for the supremum defined by the right-hand side of (3.1). -/
theorem classTime_eq_top_iff_neg_firstChern_nef (h₀ : IsKahler w₀) :
    classTime n X w₀ (firstChernClass w₀ h₀) = ⊤ ↔ IsNef n X (-firstChernClass w₀ h₀) :=
  (classTime_spec n X w₀ h₀ _).2.2

/-- Infinitude of the class time is independent of the initial Kähler metric. -/
theorem classTime_eq_top_iff_of_initial (h₀ : IsKahler w₀) (hb : IsKahler b) :
    classTime n X w₀ (firstChernClass w₀ h₀) = ⊤ ↔
      classTime n X b (firstChernClass b hb) = ⊤ := by
  rw [classTime_eq_top_iff_neg_firstChern_nef h₀, classTime_eq_top_iff_neg_firstChern_nef hb,
    firstChernClass_eq h₀ hb]

namespace IsKahlerRicciFlow

/-- Restriction preserves smooth extension at zero and the one-sided equation. -/
theorem restrict (hw : IsKahlerRicciFlow w₀ w T) (hST : S ≤ T) :
    IsKahlerRicciFlow w₀ w S := by
  obtain ⟨hs, h0, hp, hd⟩ := hw
  have hsub : Ico 0 S ⊆ Ico 0 T := Ico_subset_Ico_right hST
  refine ⟨?_, h0, (fun t ht ↦ hp t (hsub ht)), ?_⟩
  · intro e t z ht hz
    obtain ⟨G, hG, he⟩ := hs e t z (hsub ht) hz
    exact ⟨G, hG, he.filter_mono (nhdsWithin_mono _ (prod_mono hsub (Subset.refl _)))⟩
  · intro t ht e z hz
    exact (hd t (hsub ht) e z hz).mono hsub

theorem initial_kahler (hw : IsKahlerRicciFlow w₀ w T) (hT : 0 < T) : IsKahler w₀ := by
  obtain ⟨_, h0, hp, _⟩ := hw
  rw [← h0]
  exact hp 0 ⟨le_rfl, hT⟩

/-- Integrating against the initial volume gives the cohomological class
formula, with the normalization and sign from §3.1. -/
theorem class_eq (hw : IsKahlerRicciFlow w₀ w T) (h₀ : IsKahler w₀)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    classOf n X (w t) = classOf n X w₀ - (2 * Real.pi * t) • firstChernClass w₀ h₀ := by
  obtain ⟨hs, h0, hp, hd⟩ := hw
  let Ω := kahlerVolume w₀ h₀
  have hχ : ricciVolume Ω = -(-ricciVolume Ω) := (neg_neg (ricciVolume Ω)).symm
  have he := (flow_equation_iff_integral hs hp Ω hχ (ht.1.trans_lt ht.2)).mp ⟨h0, hd⟩ t ht
  calc
    _ = classOf n X (w₀ + t • (-ricciVolume Ω)) := (class_eq_iff n X _ _).mpr ⟨_, he⟩
    _ = _ := by
      rw [← neg_one_smul ℝ (ricciVolume Ω), map_add, map_smul, map_smul, neg_one_smul,
        ricciVolume_class h₀ Ω, smul_neg, smul_smul, mul_comm t, sub_eq_add_neg]

/-- A finite time interval of existence cannot extend past (3.1). -/
theorem time_le_classTime (hw : IsKahlerRicciFlow w₀ w T) (h₀ : IsKahler w₀) :
    ENNReal.ofReal T ≤ classTime n X w₀ (firstChernClass w₀ h₀) := by
  by_contra! hlt
  let τ := classTime n X w₀ (firstChernClass w₀ h₀)
  have ht : τ.toReal ∈ Ico 0 T := ⟨ENNReal.toReal_nonneg, ENNReal.toReal_lt_of_lt_ofReal hlt⟩
  have hmem : classOf n X w₀ - (2 * Real.pi * τ.toReal) • firstChernClass w₀ h₀ ∈
      kahlerCone n X := by
    rw [← hw.class_eq h₀ ht]
    obtain ⟨_, _, hp, _⟩ := hw
    exact ⟨_, hp _ ht, rfl⟩
  have hlt' : ENNReal.ofReal τ.toReal < τ := ((classTime_spec n X w₀ h₀ _).2.1 _ ht.1).mp hmem
  rw [ENNReal.ofReal_toReal (ne_top_of_lt hlt)] at hlt'
  exact lt_irrefl _ hlt'

end IsKahlerRicciFlow

/-- A single path on a half-open interval with possibly infinite endpoint.
The equation is local, so every finite initial subinterval must carry the
same solution. At time zero only the right derivative is prescribed. -/
@[expose] def IsKahlerRicciFlowOn (w₀ : ↥(closedForms n X)) (w : ℝ → ↥(closedForms n X))
    (τ : ℝ≥0∞) : Prop :=
  ∀ S : ℝ, 0 < S → ENNReal.ofReal S ≤ τ → IsKahlerRicciFlow w₀ w S

theorem isKahlerRicciFlowOn_ofReal_iff (hT : 0 < T) :
    IsKahlerRicciFlowOn w₀ w (ENNReal.ofReal T) ↔ IsKahlerRicciFlow w₀ w T := by
  constructor
  · exact fun hw ↦ hw T hT le_rfl
  · exact fun hw _ _ hST ↦ hw.restrict ((ENNReal.ofReal_le_ofReal_iff hT.le).mp hST)

namespace IsKahlerRicciFlowOn

theorem restrict (hw : IsKahlerRicciFlowOn w₀ w τ) {σ : ℝ≥0∞} (hστ : σ ≤ τ) :
    IsKahlerRicciFlowOn w₀ w σ :=
  fun S hS hSσ ↦ hw S hS (hSσ.trans hστ)

private theorem finite_interval {t : ℝ} (ht : 0 ≤ t) (ht' : ENNReal.ofReal t < τ) :
    ∃ S : ℝ, t ∈ Ico 0 S ∧ ENNReal.ofReal S ≤ τ := by
  obtain ⟨S, _, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.mp ht'
  have h := ENNReal.toReal_lt_of_lt_ofReal h1
  rw [ENNReal.toReal_ofReal ht] at h
  exact ⟨S, ⟨ht, h⟩, h2.le⟩

/-- Uniqueness for every forward interval, including infinite time. -/
theorem unique (hw : IsKahlerRicciFlowOn w₀ w τ) (hv : IsKahlerRicciFlowOn w₀ v τ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : ENNReal.ofReal t < τ) : w t = v t := by
  obtain ⟨S, htS, hS⟩ := finite_interval ht ht'
  have hp := ht.trans_lt htS.2
  exact kahlerRicciFlow_unique (hw S hp hS) (hv S hp hS) t htS

theorem class_eq (hw : IsKahlerRicciFlowOn w₀ w τ) (h₀ : IsKahler w₀)
    {t : ℝ} (ht : 0 ≤ t) (ht' : ENNReal.ofReal t < τ) :
    classOf n X (w t) = classOf n X w₀ - (2 * Real.pi * t) • firstChernClass w₀ h₀ := by
  obtain ⟨S, htS, hS⟩ := finite_interval ht ht'
  exact (hw S (ht.trans_lt htS.2) hS).class_eq h₀ htS

theorem class_mem (hw : IsKahlerRicciFlowOn w₀ w τ) (h₀ : IsKahler w₀)
    {t : ℝ} (ht : 0 ≤ t) (ht' : ENNReal.ofReal t < τ) :
    classOf n X w₀ - (2 * Real.pi * t) • firstChernClass w₀ h₀ ∈ kahlerCone n X := by
  rw [← hw.class_eq h₀ ht ht']
  obtain ⟨S, htS, hS⟩ := finite_interval ht ht'
  obtain ⟨_, _, hp, _⟩ := hw S (ht.trans_lt htS.2) hS
  exact ⟨_, hp t htS, rfl⟩

/-- The class derivative as the limit of the difference quotient. This
uses the real module topology on the quotient, with no finite-dimensional
or normability hypothesis. The limit at zero is from the right. -/
theorem tendsto_class_slope (hw : IsKahlerRicciFlowOn w₀ w τ) (h₀ : IsKahler w₀)
    {t : ℝ} (ht : 0 ≤ t) (ht' : ENNReal.ofReal t < τ) :
    letI := moduleTopology ℝ (H11 n X)
    Tendsto (fun s : ℝ ↦ (s - t)⁻¹ • (classOf n X (w s) - classOf n X (w t)))
      (𝓝[{s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < τ} \ {t}] t)
      (𝓝 (-(2 * Real.pi) • firstChernClass w₀ h₀)) := by
  let := moduleTopology ℝ (H11 n X)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hne : s ≠ t := hs.2
  rw [hw.class_eq h₀ ht ht', hw.class_eq h₀ hs.1.1 hs.1.2,
    sub_sub_sub_cancel_left, ← sub_smul, ← mul_sub, ← neg_sub s, mul_neg, ← neg_mul (2 * Real.pi) (s - t),
    mul_comm _ (s - t), ← smul_smul (s - t), inv_smul_smul₀ (sub_ne_zero.mpr hne)]

/-- The maximal time in (3.1) is an upper bound for *every* solution time. -/
theorem time_le_classTime (hw : IsKahlerRicciFlowOn w₀ w τ) (h₀ : IsKahler w₀) :
    τ ≤ classTime n X w₀ (firstChernClass w₀ h₀) := by
  by_contra! h
  obtain ⟨S, _, hS, hS'⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hp := ENNReal.ofReal_pos.mp (bot_le.trans_lt hS)
  exact hS.not_ge ((hw S hp hS'.le).time_le_classTime h₀)

/-- The existence of an immortal solution implies the nef condition. -/
theorem nef_of_immortal (hw : IsKahlerRicciFlowOn w₀ w ⊤) (h₀ : IsKahler w₀) :
    IsNef n X (-firstChernClass w₀ h₀) :=
  (classTime_eq_top_iff_neg_firstChern_nef h₀).mp (top_le_iff.mp (hw.time_le_classTime h₀))

end IsKahlerRicciFlowOn

end KAWA
