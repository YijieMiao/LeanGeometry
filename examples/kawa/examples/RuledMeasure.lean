module

public import RuledKahler
public import SurfaceChartVolume

/-! # The large affine chart of the incidence surface in Example 3.16 -/

public section
noncomputable section
namespace KAWA.Ruled

open MeasureTheory
local notation "E" => EuclideanSpace ℂ (Fin 2)
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

private theorem chart_at_zero (i j : Bool) : achart V (param i j 0) = chart i j := by
  obtain ⟨k,l,h⟩ := chart_cases (achart V (param i j 0))
  have ha : param i j 0 ∈ (achart V (param i j 0)).val.source :=
    mem_chart_source V (param i j 0)
  rw [h,← chart_symm,overlap] at ha
  rw [h]
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [direction,point,slot,baseSlot] at ha ⊢

/-- Integral of the Hermitian determinant on the ordinary affine chart.
The factor four converts to the real volume in complex dimension two. -/
theorem chart_volume {w : ↥(closedForms 2 Surface)} (hw : IsKahler w) :
    letI : MeasurableSpace E := borel E
    letI : BorelSpace E := ⟨rfl⟩
    kahlerMetricVolume hw =
      4 * ∫ y : E, (metricMatrix w (chart false true) y.ofLp).det.re := by
  refine surface_chart_volume hw (chart false true) target_eq ?_
    (param false true 0) (chart_at_zero false true)
  intro e z h₀ h₁
  obtain ⟨i,j,rfl⟩ := chart_cases e
  rw [overlap]
  cases i <;> cases j <;> simp [direction,point,baseSlot,slot,h₀,h₁]

end KAWA.Ruled
