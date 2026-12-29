module

import SectionPullEndpoint
import Mathlib.Util.AssertNoSorry

/-! # Endpoint integrals on holomorphic images and their immersed loci -/

noncomputable section
namespace KAWA
open Set Filter Function
open scoped Topology Manifold ContDiff
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

assert_no_sorry tendsto_pullback_volume_endpoint
#print axioms tendsto_pullback_volume_endpoint
assert_no_sorry mem_singularitySet_of_endpoint_pullback_zero
#print axioms mem_singularitySet_of_endpoint_pullback_zero

variable {k n : ℕ} {M N : Type*}
  [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (Fin k → ℂ) M] [ChartedSpace (Fin n → ℂ) N]
  [IsManifold 𝓘(ℂ, Fin k → ℂ) ω M] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω N]
  [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
  {q : ↥(closedForms k M)} {a c : ↥(closedForms n N)}
  {v : ℝ → ↥(closedForms n N)} {τ : ℝ}

example (ha : IsKahler a) (hv : IsKahlerRicciFlow a v τ) (ht : 0 < τ) (hq : IsKahler q)
    (g : C^ω⟮𝓘(ℂ, Fin k → ℂ), M; 𝓘(ℂ, Fin n → ℂ), N⟯)
    (hc : classOf n N c = classOf n N a - (2 * Real.pi * τ) • firstChernClass a ha) :
    Tendsto (fun s ↦ topPowerIntegral hq (holomorphicPull g (v s))) (𝓝[<] τ)
      (𝓝 (topPowerIntegral hq (holomorphicPull g c))) :=
  tendsto_pullback_volume_endpoint ha hv ht hq g hc

example (ha : IsKahler a) (hv : IsKahlerRicciFlow a v τ) (ht : 0 < τ) (hq : IsKahler q)
    (g : C^ω⟮𝓘(ℂ, Fin k → ℂ), M; 𝓘(ℂ, Fin n → ℂ), N⟯)
    (hc : classOf n N c = classOf n N a - (2 * Real.pi * τ) • firstChernClass a ha)
    (hz : topPowerIntegral hq (holomorphicPull g c) = 0)
    (p : M) (hi : Injective (mfderiv 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin n → ℂ) g p)) :
    g p ∈ singularitySet v τ :=
  mem_singularitySet_of_endpoint_pullback_zero ha hv ht hq g hc hz hi

example (ha : IsKahler a) (hv : IsKahlerRicciFlow a v τ) (ht : 0 < τ) (hq : IsKahler q)
    (g : C^ω⟮𝓘(ℂ, Fin k → ℂ), M; 𝓘(ℂ, Fin n → ℂ), N⟯)
    (hc : classOf n N c = classOf n N a - (2 * Real.pi * τ) • firstChernClass a ha)
    (hz : topPowerIntegral hq (holomorphicPull g c) = 0) :
    closure (g '' {p | Injective (mfderiv 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin n → ℂ) g p)}) ⊆
      singularitySet v τ := by
  refine closure_minimal ?_ (isClosed_singularitySet _ _)
  rintro _ ⟨p,hi,rfl⟩
  exact mem_singularitySet_of_endpoint_pullback_zero ha hv ht hq g hc hz hi

end KAWA
