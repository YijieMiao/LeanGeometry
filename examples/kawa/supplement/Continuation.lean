module

public import RestartFlow
public import SubcriticalTerminal
public import EndMetricJets
public import PotentialEstimates

/-! # Tosatti, KAWA §3.4, smooth terminal metric and continuation -/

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


/-- On every subcritical finite interval the flow extends smoothly across T.
One terminal form is both the smooth limit and the initial value for Theorem 3.5. -/
theorem subcritical_continuation (hb : IsKahler b) (hT : 0 < T) {S : ℝ} (hTS : T < S)
    (hB : ∀ t ∈ Icc 0 S, IsKahler (b + t • χ)) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (hw : IsKahlerRicciFlow b w T) :
    let φ := flowPotential hw.1 hw.2.2.choose Ω
    ∃ (f : FunR) (δ : ℝ) (v : ℝ → ↥(closedForms n X)),
      let a := b + T • χ + ddC n X f
      IsKahler a ∧ (∀ k, Tendsto (fun t ↦ scalarCKNorm b (φ t - f) k) (𝓝[<] T) (𝓝 0)) ∧
      (∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
        TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m ((w t).val e))
          (iteratedFDeriv ℝ m (a.val e)) (𝓝[<] T) K) ∧
      0 < δ ∧ IsKahlerRicciFlow a v δ ∧
      IsKahlerRicciFlow b (joinAt T w v) (T+δ) ∧
      EqOn (joinAt T w v) w (Ico 0 T) ∧ joinAt T w v T = a ∧
      ∀ s ∈ Ico 0 δ, joinAt T w v (T+s) = v s := by
  intro φ
  obtain ⟨f,⟨hp,hl,hj,hn⟩,_⟩ := subcritical_terminal hb hT hTS hB Ω hχ hw
  obtain ⟨δ,hδ,_,⟨v,_,hv⟩,_⟩ :=
    short_time_existence (n := n) (X := X) ⟨b + T • χ + ddC n X f,hp⟩
  have h := restart_flow hw hT Ω hχ f hp hl hj hδ hv
  refine ⟨f,δ,v,hp,hn,terminal_form_jet_limit hw hT Ω hχ f hj,hδ,hv,h.1,
    fun _ ht ↦ joinAt_left w v ht.2,?_,?_⟩
  · rw [joinAt_self]
    exact hv.2.1
  intro s hs
  rw [joinAt_right _ _ (le_add_of_nonneg_right hs.1),add_sub_cancel_left]

/-- In the proposed gap the background fixed in Theorem 3.6 works on
a strictly longer interval. Apply the preceding continuation theorem to it. -/
theorem continuation_of_time_gap (hb : IsKahler b)
    (hgap : flowTime b < classTime n X b (firstChernClass b hb))
    (hw : IsKahlerRicciFlowOn b w (flowTime b)) :
    let T := (flowTime b).toReal
    ∃ (δ : ℝ) (u : ℝ → ↥(closedForms n X)),
      0 < δ ∧ IsKahlerRicciFlow b u (T+δ) ∧ EqOn u w (Ico 0 T) := by
  intro T
  obtain ⟨hT,_,_,Ω,_,hs,_,hB,hχ,_⟩ := potential_estimates_of_time_gap hb hgap
  have he : ENNReal.ofReal T = flowTime b := ENNReal.ofReal_toReal (ne_top_of_lt hgap)
  obtain ⟨_,δ,v,_,_,_,hd,_,hu,heq,_⟩ :=
    subcritical_continuation hb hT hs hB Ω hχ (hw T hT he.le)
  exact ⟨δ,joinAt T w v,hd,hu,heq⟩

end KAWA
