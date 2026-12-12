module

public import LeanWorkspace.KAWA.NormalizedIndependence
public import LeanWorkspace.KAWA.NormalizedTrace

/-! # The polar and regular loci in the proof of Theorem 5.3 -/

public section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology ComplexOrder MatrixOrder

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ b₀ χ : ↥(closedForms n X)} {w b : ℝ → ↥(closedForms n X)} {ε : ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- Equation (5.7) at every point, including the poles. -/
theorem normalized_trace_extended (h₀ : IsKahler w₀) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (ψ : X → WithBot ℝ) (hψ : UpperSemicontinuous ψ)
    (hneg : ∀ x, ψ x ≤ 0)
    (hs : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → ψ (e.val.symm z) ≠ ⊥ →
      ε • metricMatrix w₀ e z ≤ metricMatrix χ e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)), IsNormalizedFlow w₀ w →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, (metricTrace h₀ (w t) x : WithTop ℝ) ≤
        (if ψ x = ⊥ then ⊤ else (↑(C * Real.exp (-C * (ψ x).unbotD 0)) : WithTop ℝ)) := by
  obtain ⟨C,hC,h⟩ := normalized_trace h₀ Ω hχ ψ hψ hneg hs hε hbar
  refine ⟨C,hC,?_⟩
  intro w hw t ht x
  split
  · exact le_top
  · rename_i hx
    exact WithTop.coe_le_coe.mpr (h w hw t ht x hx)

/-- The equality of the limiting local forms is independent of how either
limiting potential is extended across the poles. This asserts equality only.
Existence of a smooth limiting metric requires higher order estimates. -/
theorem normalized_limit_form_eq {φ ξ : ℝ → FunR} (h₀ : IsKahler w₀) (hb₀ : IsKahler b₀) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (ψ : X → WithBot ℝ) (hψ : UpperSemicontinuous ψ)
    (hneg : ∀ x, ψ x ≤ 0)
    (hs : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → ψ (e.val.symm z) ≠ ⊥ →
      ε • metricMatrix w₀ e z ≤ metricMatrix χ e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z))
    (hi : φ 0 = 0)
    (H : ∀ T : ℝ, 0 < T →
      SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
      ∀ t ∈ Ico 0 T,
        w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
        IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
          (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t)
    (hj : ξ 0 = 0)
    (G : ∀ T : ℝ, 0 < T →
      SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ξ p.2 p.1) T ∧
      ∀ t ∈ Ico 0 T,
        b t = Real.exp (-t) • b₀ + (1 - Real.exp (-t)) • χ + ddC n X (ξ t) ∧
        IsKahler (b t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ ξ s x)
          (kahlerLog (b t) Ω x - ξ t x) (Ico 0 T) t)
    (f g : X → ℝ)
    (hf : ∀ y : X, ψ y ≠ ⊥ → Tendsto (fun t ↦ φ t y) atTop (𝓝 (f y)))
    (hg : ∀ y : X, ψ y ≠ ⊥ → Tendsto (fun t ↦ ξ t y) atTop (𝓝 (g y))) :
    ∀ (e : Chart n X) z, z ∈ e.val.target → ψ (e.val.symm z) ≠ ⊥ →
      metricMatrix χ e z + leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z) =
      metricMatrix χ e z + leviMatrix (fderiv ℝ (fderiv ℝ (g ∘ e.val.symm)) z) := by
  obtain ⟨L,_,hL⟩ := normalized_limit_independent h₀ hb₀ Ω hχ ψ hψ hneg hs hε hbar hi H hj G
  intro e z hz hx
  have hc := continuous_singularExp_of_upperSemicontinuous hψ (fun x h ↦ (hs x h).1)
  have hp : 0 < (singularExp ∘ ψ) (e.val.symm z) := singularExp_pos_iff.mpr hx
  have hfg : f ∘ e.val.symm =ᶠ[𝓝 z] g ∘ e.val.symm := by
    filter_upwards [(hc.continuousAt.comp (e.val.symm.continuousAt hz)).eventually
      (lt_mem_nhds hp)] with y hy
    have h := singularExp_pos_iff.mp (show 0 < singularExp (ψ (e.val.symm y)) from hy)
    obtain ⟨h₁,h₂⟩ := hL ⟨e.val.symm y,h⟩
    exact (tendsto_nhds_unique (hf _ h) h₁).trans (tendsto_nhds_unique h₂ (hg _ h))
  rw [(hfg.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]

end KAWA
