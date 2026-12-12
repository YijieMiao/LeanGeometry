module

public import LeanWorkspace.KAWA.FlowClass
import LeanWorkspace.KAWA.FlowUniqueness

/-! # Gluing the actual solutions in KAWA §3.1

The supremum `flowTime` ranges over finite intervals that carry a solution
of the geometric equation. Gluing works even if this supremum is infinite.
If the supremum is zero the interval is empty. Positivity of the lifespan
requires short-time existence. Equality with `classTime` requires the
continuation argument of §3. These questions are left separate.
-/

public section

namespace KAWA

open Set Filter
open scoped Manifold ContDiff ENNReal Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ : ↥(closedForms n X)} {w v : ℝ → ↥(closedForms n X)} {S T : ℝ} {τ : ℝ≥0∞}

/-- Supremum of the actual positive finite solution times. The supremum
of the empty family is zero. -/
@[expose] noncomputable def flowTime (w₀ : ↥(closedForms n X)) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {S : ℝ | 0 < S ∧ ∃ v, IsKahlerRicciFlow w₀ v S})

theorem IsKahlerRicciFlow.time_le_flowTime (hw : IsKahlerRicciFlow w₀ w T) (hT : 0 < T) :
    ENNReal.ofReal T ≤ flowTime w₀ :=
  le_sSup (s := ENNReal.ofReal '' {S : ℝ | 0 < S ∧ ∃ v, IsKahlerRicciFlow w₀ v S})
    ⟨T, ⟨hT, w, hw⟩, rfl⟩

theorem IsKahlerRicciFlowOn.time_le_flowTime (hw : IsKahlerRicciFlowOn w₀ w τ) :
    τ ≤ flowTime w₀ := by
  by_contra! h
  obtain ⟨T, _, hT, hT'⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hp := ENNReal.ofReal_pos.mp (bot_le.trans_lt hT)
  exact hT.not_ge ((hw T hp hT'.le).time_le_flowTime hp)

theorem lt_flowTime_iff : τ < flowTime w₀ ↔
    ∃ (v : ℝ → ↥(closedForms n X)) (S : ℝ), τ < ENNReal.ofReal S ∧ IsKahlerRicciFlow w₀ v S := by
  rw [flowTime, lt_sSup_iff]
  constructor
  · rintro ⟨_, ⟨S, ⟨_, v, hv⟩, rfl⟩, hS⟩
    exact ⟨v, S, hS, hv⟩
  · rintro ⟨v, S, hS, hv⟩
    exact ⟨_, ⟨S, ⟨ENNReal.ofReal_pos.mp (bot_le.trans_lt hS), v, hv⟩, rfl⟩, hS⟩

theorem flowTime_pos_iff :
    0 < flowTime w₀ ↔ ∃ S : ℝ, 0 < S ∧ ∃ v, IsKahlerRicciFlow w₀ v S := by
  rw [lt_flowTime_iff]
  constructor
  · rintro ⟨v, S, hS, hv⟩
    exact ⟨S, ENNReal.ofReal_pos.mp hS, v, hv⟩
  · rintro ⟨S, hS, v, hv⟩
    exact ⟨v, S, ENNReal.ofReal_pos.mpr hS, hv⟩

theorem flowTime_le_classTime (h₀ : IsKahler w₀) :
    flowTime w₀ ≤ classTime n X w₀ (firstChernClass w₀ h₀) := by
  apply sSup_le
  rintro _ ⟨S, ⟨_, v, hv⟩, rfl⟩
  exact hv.time_le_classTime h₀

private theorem ricci_eq_of_eq {a b : ↥(closedForms n X)}
    (ha : IsKahler a) (hb : IsKahler b) (he : a = b) : ricciForm a ha = ricciForm b hb := by
  subst b
  rfl

/-- A path agreeing on initial subintervals around every time with a
smooth solution itself satisfies the original geometric equation. -/
private theorem isFlow_of_local (hT : 0 < T)
    (hl : ∀ t ∈ Ico 0 T, ∃ S : ℝ, t < S ∧ ∃ v, IsKahlerRicciFlow w₀ v S ∧ EqOn w v (Ico 0 S)) :
    IsKahlerRicciFlow w₀ w T := by
  have hp : ∀ t ∈ Ico 0 T, IsKahler (w t) := by
    intro t ht
    obtain ⟨S, hS, v, ⟨_, _, hv, _⟩, he⟩ := hl t ht
    rw [he (show t ∈ Ico 0 S from ⟨ht.1, hS⟩)]
    exact hv t ⟨ht.1, hS⟩
  refine ⟨?_, ?_, hp, ?_⟩
  · intro e t z ht hz
    obtain ⟨S, hS, v, hv, he⟩ := hl t ht
    obtain ⟨G, hG, hEq⟩ := hv.1 e t z ⟨ht.1, hS⟩ hz
    have hmem : Ico 0 S ×ˢ e.val.target ∈ 𝓝[Ico 0 T ×ˢ e.val.target] (t,z) := by
      filter_upwards [self_mem_nhdsWithin,
        continuous_fst.continuousWithinAt.eventually (eventually_lt_nhds hS)] with p hp' hp''
      exact ⟨⟨hp'.1.1, hp''⟩, hp'.2⟩
    refine ⟨G, hG, ?_⟩
    filter_upwards [hmem, hEq.filter_mono (nhdsWithin_le_of_mem hmem)] with p hp' hp''
    rw [he hp'.1, hp'']
  · obtain ⟨S, hS, v, hv, he⟩ := hl 0 ⟨le_rfl, hT⟩
    exact (he (show 0 ∈ Ico 0 S from ⟨le_rfl, hS⟩)).trans hv.2.1
  · intro t ht e z hz
    obtain ⟨S, hS, v, ⟨_, _, hv, hd⟩, he⟩ := hl t ht
    have htS : t ∈ Ico 0 S := ⟨ht.1, hS⟩
    have hmem : Ico 0 S ∈ 𝓝[Ico 0 T] t := by
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hS).filter_mono nhdsWithin_le_nhds]
        with s hs hs'
      exact ⟨hs.1, hs'⟩
    rw [ricci_eq_of_eq (hp t ht) (hv t htS) (he htS)]
    apply ((hd t htS e z hz).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq_of_mem _ ht
    filter_upwards [hmem] with s hs
    rw [he hs]

/-- Glue all solutions with the same initial metric. The extension at
zero is proved even if the supremum is zero, in which case the time set
of the evolution equation is empty. -/
theorem exists_flow_on_flowTime (w₀ : ↥(closedForms n X)) :
    ∃ w : ℝ → ↥(closedForms n X), w 0 = w₀ ∧ IsKahlerRicciFlowOn w₀ w (flowTime w₀) := by
  classical
  have localFlow (t : ℝ) (ht : ENNReal.ofReal t < flowTime w₀) :=
    lt_flowTime_iff.mp ht
  let w : ℝ → ↥(closedForms n X) :=
    fun t ↦ if ht : ENNReal.ofReal t < flowTime w₀ then (localFlow t ht).choose t else w₀
  have agree (S : ℝ) (hS : 0 < S) (v : ℝ → ↥(closedForms n X))
      (hv : IsKahlerRicciFlow w₀ v S) : EqOn w v (Ico 0 S) := by
    intro t ht
    have ht' := ((ENNReal.ofReal_lt_ofReal_iff hS).mpr ht.2).trans_le (hv.time_le_flowTime hS)
    simp only [w, dite_eq_left ht']
    obtain ⟨T, hT, hT'⟩ := (localFlow t ht').choose_spec
    have htT := (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp (bot_le.trans_lt hT))).mp hT
    exact kahlerRicciFlow_unique (hT'.restrict (min_le_left T S)) (hv.restrict (min_le_right T S))
      t ⟨ht.1, lt_min htT ht.2⟩
  refine ⟨w, ?_, ?_⟩
  · unfold w
    split
    · rename_i h0
      obtain ⟨_, _, hv⟩ := (localFlow 0 h0).choose_spec
      exact hv.2.1
    · rfl
  · intro T hT hT'
    apply isFlow_of_local hT
    intro t ht
    have ht' := ((ENNReal.ofReal_lt_ofReal_iff hT).mpr ht.2).trans_le hT'
    obtain ⟨v, S, hS, hv⟩ := localFlow t ht'
    have hS' := ENNReal.ofReal_pos.mp (bot_le.trans_lt hS)
    exact ⟨S, (ENNReal.ofReal_lt_ofReal_iff hS').mp hS, v, hv, agree S hS' v hv⟩

theorem exists_flow_iff_le_flowTime :
    (∃ w, IsKahlerRicciFlowOn w₀ w τ) ↔ τ ≤ flowTime w₀ := by
  constructor
  · rintro ⟨w, hw⟩
    exact hw.time_le_flowTime
  · intro hτ
    obtain ⟨w, _, hw⟩ := exists_flow_on_flowTime w₀
    exact ⟨w, hw.restrict hτ⟩

/-- A maximal forward solution has a nonempty time interval and admits
no extension to a strictly larger one with the same initial value. -/
@[expose] def IsForwardMaximal (w₀ : ↥(closedForms n X)) (w : ℝ → ↥(closedForms n X))
    (τ : ℝ≥0∞) : Prop :=
  0 < τ ∧ IsKahlerRicciFlowOn w₀ w τ ∧
    ¬ ∃ (σ : ℝ≥0∞) (v : ℝ → ↥(closedForms n X)), τ < σ ∧
      IsKahlerRicciFlowOn w₀ v σ ∧ EqOn v w {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ}

/-- Maximality is equivalent to attaining the supremum of actual times.
The extension in the forward implication agrees pointwise by uniqueness. -/
theorem isForwardMaximal_iff : IsForwardMaximal w₀ w τ ↔
    0 < τ ∧ IsKahlerRicciFlowOn w₀ w τ ∧ τ = flowTime w₀ := by
  constructor
  · rintro ⟨hτ, hw, hmax⟩
    refine ⟨hτ, hw, le_antisymm hw.time_le_flowTime ?_⟩
    by_contra! h
    obtain ⟨v, _, hv⟩ := exists_flow_on_flowTime w₀
    exact hmax ⟨_, v, h, hv, fun _ ht ↦ (hv.restrict h.le).unique hw ht.1 ht.2⟩
  · rintro ⟨hτ, hw, rfl⟩
    refine ⟨hτ, hw, ?_⟩
    rintro ⟨σ, v, hσ, hv, _⟩
    exact hσ.not_ge hv.time_le_flowTime

theorem exists_forwardMaximal_iff :
    (∃ w, IsForwardMaximal w₀ w τ) ↔ 0 < τ ∧ τ = flowTime w₀ := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨hτ, _, he⟩ := isForwardMaximal_iff.mp hw
    exact ⟨hτ, he⟩
  · rintro ⟨hτ, rfl⟩
    obtain ⟨w, _, hw⟩ := exists_flow_on_flowTime w₀
    exact ⟨w, isForwardMaximal_iff.mpr ⟨hτ, hw, rfl⟩⟩

/-- Every solution agrees with the maximal one on its full domain. -/
theorem IsForwardMaximal.extends_solution (hw : IsForwardMaximal w₀ w τ)
    {σ : ℝ≥0∞} (hv : IsKahlerRicciFlowOn w₀ v σ) :
    σ ≤ τ ∧ EqOn v w {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < σ} := by
  obtain ⟨_, hw', rfl⟩ := isForwardMaximal_iff.mp hw
  exact ⟨hv.time_le_flowTime,
    fun _ ht ↦ hv.unique (hw'.restrict hv.time_le_flowTime) ht.1 ht.2⟩

/-- Both the interval and the path on that interval are unique. -/
theorem IsForwardMaximal.unique (hw : IsForwardMaximal w₀ w τ)
    {σ : ℝ≥0∞} (hv : IsForwardMaximal w₀ v σ) :
    σ = τ ∧ EqOn v w {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ} := by
  obtain ⟨hστ, _⟩ := hw.extends_solution hv.2.1
  obtain ⟨hτσ, he⟩ := hv.extends_solution hw.2.1
  exact ⟨le_antisymm hστ hτσ, he.symm⟩

/-- Infinite actual time is equivalent to an immortal solution. -/
theorem exists_immortal_iff_flowTime_eq_top :
    (∃ w, IsKahlerRicciFlowOn w₀ w ⊤) ↔ flowTime w₀ = ⊤ :=
  exists_flow_iff_le_flowTime.trans top_le_iff

/-- Conditional reduction of Corollary 3.2 to the remaining equality of lifespans. -/
theorem exists_immortal_iff_nef_of_flowTime_eq (h₀ : IsKahler w₀)
    (h : flowTime w₀ = classTime n X w₀ (firstChernClass w₀ h₀)) :
    (∃ w, IsKahlerRicciFlowOn w₀ w ⊤) ↔ IsNef n X (-firstChernClass w₀ h₀) := by
  rw [exists_immortal_iff_flowTime_eq_top, h, classTime_eq_top_iff_neg_firstChern_nef h₀]

/-- The remaining gap in the maximal existence assertion of Theorem 3.1
is precisely the equality of the geometric and cohomological times. -/
theorem exists_forwardMaximal_at_classTime_iff (h₀ : IsKahler w₀) :
    (∃ w, IsForwardMaximal w₀ w (classTime n X w₀ (firstChernClass w₀ h₀))) ↔
      flowTime w₀ = classTime n X w₀ (firstChernClass w₀ h₀) := by
  rw [exists_forwardMaximal_iff, and_iff_right (classTime_spec n X w₀ h₀ _).1, eq_comm]

end KAWA
