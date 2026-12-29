module

import SectionLocalPull
import Mathlib.Util.AssertNoSorry

/-! # Vanishing volume at one immersed point and on an immersed image -/

noncomputable section
namespace KAWA
open Set Filter Function
open scoped Topology Manifold ContDiff
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

assert_no_sorry mem_singularitySet_of_pullback_volume_zero
#print axioms mem_singularitySet_of_pullback_volume_zero

variable {k n : ℕ} {M N : Type*}
  [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (Fin k → ℂ) M] [ChartedSpace (Fin n → ℂ) N]
  [IsManifold 𝓘(ℂ,Fin k → ℂ) ω M] [IsManifold 𝓘(ℂ,Fin n → ℂ) ω N]
  [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
  {q : ↥(closedForms k M)} {a : ↥(closedForms n N)}
  {v : ℝ → ↥(closedForms n N)} {τ : ℝ}

example (ha : IsKahler a) (hv : IsKahlerRicciFlow a v τ) (ht : 0 < τ) (hq : IsKahler q)
    (g : C^ω⟮𝓘(ℂ, Fin k → ℂ), M; 𝓘(ℂ, Fin n → ℂ), N⟯)
    (hz : Tendsto (fun s ↦ topPowerIntegral hq (holomorphicPull g (v s))) (𝓝[<] τ) (𝓝 0))
    (p : M) (hi : Injective (mfderiv 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin n → ℂ) g p)) :
    g p ∈ singularitySet v τ :=
  mem_singularitySet_of_pullback_volume_zero ha hv ht hq g hz hi

example (ha : IsKahler a) (hv : IsKahlerRicciFlow a v τ) (ht : 0 < τ) (hq : IsKahler q)
    (g : C^ω⟮𝓘(ℂ, Fin k → ℂ), M; 𝓘(ℂ, Fin n → ℂ), N⟯)
    (hz : Tendsto (fun s ↦ topPowerIntegral hq (holomorphicPull g (v s))) (𝓝[<] τ) (𝓝 0))
    (hi : ∀ p, Injective (mfderiv 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin n → ℂ) g p)) :
    range g ⊆ singularitySet v τ := by
  rintro _ ⟨p,rfl⟩
  exact mem_singularitySet_of_pullback_volume_zero ha hv ht hq g hz (hi p)

end KAWA
