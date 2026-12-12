module

public import LeanWorkspace.KAWA.TraceEstimate
public import LeanWorkspace.KAWA.TerminalPotential
public import LeanWorkspace.KAWA.TerminalJets

/-! # Positivity of the terminal form under convergence of the potential Hessians -/

public section
namespace KAWA
open Filter Set
open scoped ContDiff Manifold Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ χ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- Only convergence at each fixed point in each chart is needed to pass
the strict lower bound. The limiting form is not assumed positive. -/
theorem terminal_form_limit (hw : IsKahlerRicciFlow w₀ w T) (hT : 0 < T)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) (f : FunR)
    (hl : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Tendsto (fun t ↦ iteratedFDeriv ℝ 2
        (flowPotential hw.1 hw.2.2.choose Ω t ∘ e.val.symm) z)
        (𝓝[<] T) (𝓝 (iteratedFDeriv ℝ 2 (f ∘ e.val.symm) z))) :
    ∀ (e : Chart n X) z, z ∈ e.val.target →
      Tendsto (fun t ↦ (w t).val e z) (𝓝[<] T) (𝓝 ((w₀ + T • χ + ddC n X f).val e z)) := by
  intro e z hz
  have H (g : FunR) : (ddC n X g).val e z =
      ddCOfHessian n (iteratedFDeriv ℝ 2 (g ∘ e.val.symm) z) :=
    (ddC_apply g e hz).trans (extDeriv_dC_eq_ddCOfHessian ((smooth_in_chart g e hz).of_le (by simp)))
  have h : Tendsto (fun t ↦ (ddC n X (flowPotential hw.1 hw.2.2.choose Ω t)).val e z)
      (𝓝[<] T) (𝓝 ((ddC n X f).val e z)) := by
    simp_rw [H]
    exact ((ddCOfHessian n).continuous.tendsto _).comp (hl e z hz)
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  apply ((tendsto_const_nhds (x := w₀.val e z) |>.add (ht.smul_const (χ.val e z))).add h).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)] with t ht ht₀
  exact (congrArg (fun a : ↥(closedForms n X) ↦ a.val e z)
    (hw.potential_form Ω hχ (t := t) ⟨le_of_lt ht₀,ht⟩)).symm

theorem initial_terminal_form_isKahler (h₀ : IsKahler w₀) (hpos : 0 < flowTime w₀)
    (hgap : flowTime w₀ < classTime n X w₀ (firstChernClass w₀ h₀))
    (hw : IsKahlerRicciFlow w₀ w (flowTime w₀).toReal)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) (f : FunR)
    (hl : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Tendsto (fun t ↦ iteratedFDeriv ℝ 2
        (flowPotential hw.1 hw.2.2.choose Ω t ∘ e.val.symm) z)
        (𝓝[<] (flowTime w₀).toReal) (𝓝 (iteratedFDeriv ℝ 2 (f ∘ e.val.symm) z))) :
    IsKahler (w₀ + (flowTime w₀).toReal • χ + ddC n X f) := by
  obtain ⟨C,hC,hb⟩ := initial_metric_equivalence h₀ hpos hgap
  have hT := (initial_background h₀ hpos hgap).1
  intro e z hz v hv
  have h := terminal_form_limit hw hT Ω hχ f hl e z hz
  have he := ((ContinuousAlternatingMap.apply ℝ V ℝ ![v,Complex.I • v]).continuous.tendsto _).comp h
  apply lt_of_lt_of_le (mul_pos (inv_pos.mpr hC) (h₀ e z hz v hv))
  apply ge_of_tendsto he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)] with t ht ht₀
  exact (hb w hw t ⟨le_of_lt ht₀,ht⟩ e z hz v).1

/-- Combine the compactness and positivity steps in the contradiction setup
of §3.4. The missing positive-order estimates are explicit. All background
choices precede the flow, and the limit is constructed after obtaining bounds. -/
theorem initial_terminal_solution_of_bounds (h₀ : IsKahler w₀) (hpos : 0 < flowTime w₀)
    (hgap : flowTime w₀ < classTime n X w₀ (firstChernClass w₀ h₀)) :
    let T := (flowTime w₀).toReal
    ∃ (S : ℝ) (χ : ↥(closedForms n X)) (Ω : PositiveVolume n X) (A : ℝ),
      T < S ∧ (∀ t ∈ Icc 0 S, IsKahler (w₀ + t • χ)) ∧ ricciVolume Ω = -χ ∧ 0 < A ∧
      ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
        let φ := flowPotential hw.1 hw.2.2.choose Ω
        (∀ (e : Chart n X) (m : ℕ), 0 < m → ∀ K : Set V, IsCompact K → K ⊆ e.val.target →
          ∃ C : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (φ t ∘ e.val.symm) z‖ ≤ C) →
        ∃! f : FunR, IsKahler (w₀ + T • χ + ddC n X f) ∧
          TendstoUniformly (fun s ↦ ⇑(φ s)) (⇑f) (𝓝[<] T) ∧
          (∀ t ∈ Ico 0 T, ∀ x : X, |f x - φ t x| ≤ A * (T - t)) ∧
          (∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
            TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m (φ t ∘ e.val.symm))
              (iteratedFDeriv ℝ m (f ∘ e.val.symm)) (𝓝[<] T) K) ∧
          (∀ (e : Chart n X) z, z ∈ e.val.target →
            Tendsto (fun t ↦ (w t).val e z) (𝓝[<] T) (𝓝 ((w₀ + T • χ + ddC n X f).val e z))) := by
  intro T
  obtain ⟨S,χ,Ω,A,hTS,hB,hχ,hA,h⟩ := initial_terminal_potential_smooth h₀ hpos hgap
  refine ⟨S,χ,Ω,A,hTS,hB,hχ,hA,?_⟩
  intro w hw φ hb
  obtain ⟨f,⟨hf,he,hjets⟩,hu⟩ := h w hw hb
  have h₂ (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :=
    (hjets e 2 {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at (mem_singleton z)
  refine ⟨f,⟨initial_terminal_form_isKahler h₀ hpos hgap hw Ω hχ f h₂,hf,he,hjets,
    terminal_form_limit hw (initial_background h₀ hpos hgap).1 Ω hχ f h₂⟩,?_⟩
  rintro g ⟨_,hg,he',hjets',_⟩
  exact hu g ⟨hg,he',hjets'⟩

end KAWA
