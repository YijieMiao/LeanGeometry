module

public import RFlow

/-! # Consequences of a barrier smooth away from its poles

These arguments only use the off-pole inequality of KAWA Theorem 4.9.
They impose no logarithmic representation or test-function inequality.
-/

public section
noncomputable section
namespace KAWA.CT
open Function Filter Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology ComplexOrder MatrixOrder ENNReal
set_option maxHeartbeats 2600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ,Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "Q" => (Fin n → ℂ)


/-- The analytic step of 4.3 uses closedness of the null set, without
requiring a modification or any information about the singular fibres. -/
theorem convergence_from_barrier (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T)
    (ht : 0 < T) (he : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp)
    (ψ : X → WithBot ℝ) (hψ : UpperSemicontinuous ψ)
    (hs : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt 𝓘(ℝ,Q) 𝓘(ℝ,ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x)
    {ε : ℝ} (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → ψ (e.val.symm z) ≠ ⊥ →
      ε • metricMatrix p e z ≤ metricMatrix α e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z))
    (hsub : {x | ψ x = ⊥} ⊆ integralNull α) (hcl : IsClosed (integralNull α))
    (hne : integralNull α ≠ univ) :
    singularitySet w T ⊆ integralNull α ∧
    ∃ U : Opens X, (U : Set X) = (integralNull α)ᶜ ∧
      ∃ (_hU : Nonempty U) (g : ↥(closedForms n U)), OpenDomain.IsKahler g ∧
        SmoothTerminalOn U w T g := by
  obtain ⟨hS,hl⟩ := smooth_limit_of_poles hp hw ht he ψ hψ hs hε hbar
  let U : Opens X := ⟨(integralNull α)ᶜ,hcl.isOpen_compl⟩
  have non : Nonempty U := Set.nonempty_coe_sort.mpr (Set.nonempty_compl.mpr hne)
  exact ⟨hS.trans hsub,U,rfl,non,hl U (fun _ h hz ↦ h (hsub hz))⟩

/-- With modifications, closedness and properness follow from a single
finite witness and the two proved inclusions. -/
theorem regular_equality_from_barrier (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T)
    (ht : 0 < T) (he : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp)
    (hr : HasModifications n X)
    (ψ : X → WithBot ℝ) (hψ : UpperSemicontinuous ψ)
    (hs : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt 𝓘(ℝ,Q) 𝓘(ℝ,ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x)
    {ε : ℝ} (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → ψ (e.val.symm z) ≠ ⊥ →
      ε • metricMatrix p e z ≤ metricMatrix α e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z))
    (hsub : {x | ψ x = ⊥} ⊆ integralNull α) {x₀ : X} (hx : ψ x₀ ≠ ⊥) :
    singularitySet w T = integralNull α ∧ integralNull α = {x | ψ x = ⊥} ∧
    (∀ x, x ∈ singularitySet w T ↔ ∃ (m : ℕ) (V : Set X), 0 < m ∧
      IsIrreducibleAnalyticSubvariety Q V ∧ (regularPart (n := n) m V).Nonempty ∧ x ∈ V ∧
      Tendsto (fun t ↦ regularIntegral m V (w t)) (𝓝[<] T) (𝓝 0)) ∧
    ∃ U : Opens X, (U : Set X) = (integralNull α)ᶜ ∧
      ∃ (_hU : Nonempty U) (g : ↥(closedForms n U)), OpenDomain.IsKahler g ∧
        SmoothTerminalOn U w T g := by
  have hS := (smooth_limit_of_poles hp hw ht he ψ hψ hs hε hbar).1
  have hN := integralNull_subset_singular hp hw ht he hr
  have h₁ := Subset.antisymm (hS.trans hsub) hN
  have h₂ := Subset.antisymm (hN.trans hS) hsub
  have hcl : IsClosed (integralNull α) := h₁ ▸ isClosed_singularitySet w T
  have hn : integralNull α ≠ univ := fun h ↦ hx ((hN.trans hS) (h.symm ▸ mem_univ x₀))
  refine ⟨h₁,h₂,fun x ↦ ?_,(convergence_from_barrier hp hw ht he ψ hψ hs hε hbar hsub hcl hn).2⟩
  rw [h₁]
  exact mem_integralNull_iff_vanishing hp hw ht he hr x

end KAWA.CT
