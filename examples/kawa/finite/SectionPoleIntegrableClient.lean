module

import SectionPoleIntegrable
import Mathlib.Util.AssertNoSorry

/-! # Logarithmic poles and arbitrary smooth volumes on the incidence surface -/

noncomputable section
namespace KAWA.Ruled
open MeasureTheory
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
private local instance : MeasurableSpace Surface := borel Surface
private local instance : BorelSpace Surface := ⟨rfl⟩

assert_no_sorry poleWeight_ae_pos
#print axioms poleWeight_ae_pos
assert_no_sorry poleWeight_log_integrable
#print axioms poleWeight_log_integrable

variable {q : ↥(closedForms 2 Surface)} {r : ℝ}

example (hq : IsKahler q) (Θ : PositiveVolume 2 Surface) (hr : 0 < r) :
    ∀ᵐ y ∂positiveVolumeMeasure hq Θ, 0 < poleWeight r y :=
  poleWeight_ae_pos hq Θ hr

example (hq : IsKahler q) (Θ : PositiveVolume 2 Surface) (hr : 0 < r) :
    Integrable (fun y ↦ Real.log (poleWeight r y)) (positiveVolumeMeasure hq Θ) :=
  poleWeight_log_integrable hq Θ hr

example (hq : IsKahler q) (Θ : PositiveVolume 2 Surface) (hr : 0 < r) :
    LocallyIntegrable (Real.log ∘ poleWeight r) (positiveVolumeMeasure hq Θ) :=
  (poleWeight_log_integrable hq Θ hr).locallyIntegrable

end KAWA.Ruled
