module

import KAWAGlue
import Mathlib.Util.AssertNoSorry

/-! # Public tests for EAbove -/

noncomputable section
namespace KAWA.CT
open Filter Set Function IsManifold
open scoped Manifold Topology ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 2100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)}
local notation "Q" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Q), X; 𝓘(ℝ, ℝ), ℝ⟯

open MeasureTheory
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hp : IsKahler p) {u w : X → WithBot ℝ}
    (hm : ∀ x, WeakModelAt n u x) (hd : Dense {x | u x ≠ ⊥}) (hw : Continuous w)
    (hle : ∀ x, u x ≤ w x) (Ω : PositiveVolume n X) :
    Integrable (fun x ↦ (w x).unbotD 0) (positiveVolumeMeasure hp Ω) ∧
    ∀ᵐ x ∂positiveVolumeMeasure hp Ω, w x ≠ ⊥ :=
  volume_of_minorant hp hm hd hw hle Ω

assert_no_sorry KAWA.CT.volume_of_minorant
#print axioms KAWA.CT.volume_of_minorant

end KAWA.CT
