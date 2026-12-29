module

import SeamSmooth
import Mathlib.Util.AssertNoSorry

/-! # Transfer joint scalar regularity at the join to the reconstructed metric -/

namespace KAWA.SeamSmoothClient
open Set
open scoped ContDiff Manifold

assert_no_sorry smooth_of_spatial_evolution
#print axioms smooth_of_spatial_evolution

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]

example {S T : ℝ} (b χ : ↥(closedForms n X)) (Ω : PositiveVolume n X)
    (u : ℝ → C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯)
    (h : 0 < T) (hi : SmoothScalarFamily (n := n) (fun p ↦ u p.2 p.1) T)
    (hc : ∀ (e : Chart n X) (k : ℕ), ContinuousOn (fun q : ℝ × (Fin n → ℂ) ↦
      iteratedFDeriv ℝ k (u q.1 ∘ e.val.symm) q.2) (Ico 0 S ×ˢ e.val.target))
    (he : ∀ t ∈ Ico 0 S, IsKahler (b + t • χ + ddC n X (u t)) ∧
      ∀ x : X, HasDerivWithinAt (fun s ↦ u s x)
        (kahlerLog (b + t • χ + ddC n X (u t)) Ω x) (Ico 0 S) t) :
    SmoothScalarFamily (n := n) (fun p ↦ u p.2 p.1) S ∧
      SmoothMetricFamily (fun t ↦ b + t • χ + ddC n X (u t)) S := by
  have hscalar : SmoothScalarFamily (n := n) (fun p ↦ u p.2 p.1) S :=
    smooth_of_spatial_evolution h Ω hi hc he
  exact ⟨hscalar, smoothMetricFamily_of_potential b χ hscalar⟩

end KAWA.SeamSmoothClient
