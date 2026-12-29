module

import SurfaceChartVolume
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA

open MeasureTheory Set
open scoped Manifold ContDiff
local notation "E" => EuclideanSpace ℂ (Fin 2)
local notation "V" => (Fin 2 → ℂ)

assert_no_sorry KAWA.surface_chart_volume
#print axioms KAWA.surface_chart_volume

example {X : Type*} [TopologicalSpace X] [ChartedSpace V X]
    [IsManifold 𝓘(ℂ, V) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms 2 X)} (hw : IsKahler w) (e : Chart 2 X)
    (htarget : ∀ f : Chart 2 X, f.val.target = univ)
    (hdense : ∀ (f : Chart 2 X) (z : V), z 0 ≠ 0 → z 1 ≠ 0 → f.val.symm z ∈ e.val.source)
    (a : X) (hae : achart V a = e) :
    letI : MeasurableSpace E := borel E
    letI : BorelSpace E := ⟨rfl⟩
    kahlerMetricVolume hw = 4 * ∫ y : E, (metricMatrix w e y.ofLp).det.re :=
  surface_chart_volume hw e htarget hdense a hae

end KAWA
