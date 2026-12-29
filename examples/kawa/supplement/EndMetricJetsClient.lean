module

import EndMetricJets
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA
open Filter Set
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b χ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

assert_no_sorry KAWA.terminal_form_jet_limit
#print axioms KAWA.terminal_form_jet_limit
assert_no_sorry KAWA.terminal_metricMatrix_jet_limit
#print axioms KAWA.terminal_metricMatrix_jet_limit

example (hw : IsKahlerRicciFlow b w T) (hT : 0 < T)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) (f : FunR)
    (hjet : ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
      TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m
        (flowPotential hw.1 hw.2.2.choose Ω t ∘ e.val.symm))
        (iteratedFDeriv ℝ m (f ∘ e.val.symm)) (𝓝[<] T) K)
    (e : Chart n X) (m : ℕ) (K : Set V) (hK : IsCompact K) (hs : K ⊆ e.val.target) :
    TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m ((w t).val e))
      (iteratedFDeriv ℝ m ((b + T • χ + ddC n X f).val e)) (𝓝[<] T) K :=
  terminal_form_jet_limit hw hT Ω hχ f hjet e m K hK hs

example (hw : IsKahlerRicciFlow b w T) (hT : 0 < T)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) (f : FunR)
    (hjet : ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
      TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m
        (flowPotential hw.1 hw.2.2.choose Ω t ∘ e.val.symm))
        (iteratedFDeriv ℝ m (f ∘ e.val.symm)) (𝓝[<] T) K)
    (e : Chart n X) (m : ℕ) (K : Set V) (hK : IsCompact K) (hs : K ⊆ e.val.target) :
    TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m (metricMatrix (w t) e))
      (iteratedFDeriv ℝ m (metricMatrix (b + T • χ + ddC n X f) e)) (𝓝[<] T) K :=
  terminal_metricMatrix_jet_limit hw hT Ω hχ f hjet e m K hK hs

end KAWA
