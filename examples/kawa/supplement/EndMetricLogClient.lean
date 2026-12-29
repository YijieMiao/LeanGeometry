module

import EndMetricLog
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA
open Filter Set
open scoped ContDiff Manifold Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b χ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

assert_no_sorry KAWA.terminal_kahlerLog_limit
#print axioms KAWA.terminal_kahlerLog_limit

example (hw : IsKahlerRicciFlow b w T) (hT : 0 < T)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) (f : FunR)
    (hl : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Tendsto (fun t ↦ iteratedFDeriv ℝ 2
        (flowPotential hw.1 hw.2.2.choose Ω t ∘ e.val.symm) z)
        (𝓝[<] T) (𝓝 (iteratedFDeriv ℝ 2 (f ∘ e.val.symm) z)))
    (hp : IsKahler (b + T • χ + ddC n X f)) (x : X) :
    Tendsto (fun t ↦ kahlerLog (w t) Ω x) (𝓝[<] T)
      (𝓝 (kahlerLog (b + T • χ + ddC n X f) Ω x)) :=
  terminal_kahlerLog_limit hw hT Ω hχ f hl hp x

end KAWA
