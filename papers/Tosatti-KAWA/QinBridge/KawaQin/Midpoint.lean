module

public import KawaQin.TimeSlab
public import KawaQin.FlowCompactness

/-! # The remaining interior estimate in the convergence part of Theorem 5.2 -/

public section
namespace KAWA
open Set
open scoped Manifold ContDiff Matrix.Norms.Elementwise
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}
local notation "V" => Fin n → ℂ

/-- Reduction to positive-order estimates at time 1/2 for arbitrary comparable
solutions on [0,1). The order-zero bound and all compactness are proved here. -/
theorem negative_smooth_convergence_of_interior_estimate (h₀ : IsKahler w₀)
    (hneg : -firstChernClass w₀ h₀ ∈ kahlerCone n X) (hw : IsKahlerRicciFlowOn w₀ w ⊤)
    (hmid : ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
      0 < m → ∀ D : ℝ, 0 < D → ∃ A : ℝ,
      ∀ (a : ↥(closedForms n X)) (v : ℝ → ↥(closedForms n X)),
        IsKahlerRicciFlow a v 1 →
        (∀ σ ∈ Ico (0 : ℝ) 1, ∀ (f : Chart n X) y, y ∈ f.val.target → ∀ u : V,
          D⁻¹ * w₀.val f y ![u,Complex.I • u] ≤ (v σ).val f y ![u,Complex.I • u] ∧
          (v σ).val f y ![u,Complex.I • u] ≤ D * w₀.val f y ![u,Complex.I • u]) →
        ∀ z ∈ K, ‖iteratedFDeriv ℝ m ((v (1/2)).val e) z‖ ≤ A) :
    ∃ (b : ↥(closedForms n X)) (hp : IsKahler b), ricciForm b hp = -b ∧
      SmoothLimitOn ⊤ (fun t ↦ (1 / t) • w t) b.val ∧
      ∀ (a : ↥(closedForms n X)) (ha : IsKahler a), ricciForm a ha = -a → a = b :=
  (negative_rescaled_convergence_iff_bounds h₀ hneg hw).mpr
    (negative_normalized_jet_bounds_of_midpoint h₀ hneg hw hmid)

end KAWA
