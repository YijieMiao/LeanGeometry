module

public import Continuation

/-!
# Tosatti, KAWA Theorem 3.1 and Corollary 3.2

The actual and cohomological suprema agree in the extended nonnegative
reals. The solution on the full half-open interval is unique, with no
constraint on how a total representative is defined outside the interval.
-/

public section
noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b χ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


/-- The missing inequality of (3.1), by continuation at a proposed gap. -/
theorem classTime_le_flowTime (hb : IsKahler b) :
    classTime n X b (firstChernClass b hb) ≤ flowTime b := by
  by_contra! hgap
  obtain ⟨w,_,hw⟩ := exists_flow_on_flowTime b
  obtain ⟨δ,u,hδ,hu,_⟩ := continuation_of_time_gap hb hgap hw
  let T := (flowTime b).toReal
  have h : 0 < T+δ := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hδ
  have he : ENNReal.ofReal T = flowTime b := ENNReal.ofReal_toReal (ne_top_of_lt hgap)
  exact ((ENNReal.ofReal_lt_ofReal_iff h).mpr (lt_add_of_pos_right T hδ)).not_ge
    ((hu.time_le_flowTime h).trans he.ge)

theorem flowTime_eq_classTime (hb : IsKahler b) :
    flowTime b = classTime n X b (firstChernClass b hb) :=
  le_antisymm (flowTime_le_classTime hb) (classTime_le_flowTime hb)

/-- KAWA Theorem 3.1. The same maximal solution extends every solution,
agrees with every other maximal solution and has the endpoint of (3.1). -/
theorem maximal_existence_time (hb : IsKahler b) :
    let τ := classTime n X b (firstChernClass b hb)
    0 < τ ∧ flowTime b = τ ∧
      ∃ w : ℝ → ↥(closedForms n X), w 0 = b ∧ IsForwardMaximal b w τ ∧
        (∀ (σ : ℝ≥0∞) (v : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn b v σ →
          σ ≤ τ ∧ EqOn v w {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < σ}) ∧
        (∀ (σ : ℝ≥0∞) (v : ℝ → ↥(closedForms n X)), IsForwardMaximal b v σ →
          σ = τ ∧ EqOn v w {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ}) := by
  intro τ
  have he := flowTime_eq_classTime hb
  have hp := positive_flow_time hb
  obtain ⟨w,h0,hw⟩ := exists_flow_on_flowTime b
  have h : IsForwardMaximal b w τ := by
    rw [← show flowTime b = τ from he]
    exact isForwardMaximal_iff.mpr ⟨hp,hw,rfl⟩
  exact ⟨h.1,he,w,h0,h,fun _ _ hv ↦ h.extends_solution hv,fun _ _ hv ↦ h.unique hv⟩

/-- Literal uniqueness of the Kähler metric path on the stated time domain. -/
theorem unique_maximal_flow (g₀ : KahlerMetric n X) :
    let τ := classTime n X g₀.val (firstChernClass g₀.val g₀.property)
    0 < τ ∧ ∃! g : ↥{t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ} → KahlerMetric n X,
      ∃ w : ℝ → ↥(closedForms n X), IsForwardMaximal g₀.val w τ ∧
        ∀ t, w t.val = (g t).val := by
  intro τ
  obtain ⟨hp,_,w,_,hw,_,hu⟩ := maximal_existence_time g₀.property
  have hk (t : ↥{t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ}) : IsKahler (w t.val) := by
    obtain ⟨S,_,h₁,h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp t.property.2
    have hs := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le h₁)
    exact (hw.2.1 S hs h₂.le).2.2.choose _ ⟨t.property.1,(ENNReal.ofReal_lt_ofReal_iff hs).mp h₁⟩
  let g := fun t : ↥{t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ} ↦
    (⟨w t.val,hk t⟩ : KahlerMetric n X)
  refine ⟨hp,g,⟨w,hw,fun _ ↦ rfl⟩,?_⟩
  rintro g' ⟨v,hv,he⟩
  funext t
  exact Subtype.ext ((he t).symm.trans ((hu τ v hv).2 t.property))

/-- KAWA Corollary 3.2. -/
theorem immortal_iff_nef (hb : IsKahler b) :
    (∃ w, IsKahlerRicciFlowOn b w ⊤) ↔ IsNef n X (-firstChernClass b hb) :=
  exists_immortal_iff_nef_of_flowTime_eq hb (flowTime_eq_classTime hb)

end KAWA
