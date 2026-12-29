module

import CompactNorm
import LeanGeometry.KahlerRicciFlow.MongeAmpere
import Mathlib.Util.AssertNoSorry

/-! # Compact time estimates for smooth families and flow potentials -/

noncomputable section
namespace KAWA
open Set
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 1024

assert_no_sorry scalarCKNorm_compact
#print axioms scalarCKNorm_compact

example (hb : IsKahler b) {φ : ℝ → FunR} {T S : ℝ} (ht : T < S)
    (hf : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) S) (k : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 T, scalarCKNorm b (φ t) k ≤ C :=
  scalarCKNorm_compact hb (φ := φ) ht hf k

example (hb : IsKahler b) {T S : ℝ} (ht : T < S) (w : ℝ → ↥(closedForms n X))
    (hw : IsKahlerRicciFlow b w S) (Ω : PositiveVolume n X) (k : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 T, scalarCKNorm b (flowPotential hw.1 hw.2.2.choose Ω t) k ≤ C :=
  scalarCKNorm_compact hb (φ := flowPotential hw.1 hw.2.2.choose Ω) ht
    (flowPotential_smooth hw.1 hw.2.2.choose Ω) k

end KAWA
