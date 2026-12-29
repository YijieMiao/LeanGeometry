module

import FSIntegral
import Mathlib.Util.AssertNoSorry

open KAWA Set MeasureTheory
open scoped Manifold ContDiff
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w : ↥(closedForms 1 X)}
local notation "V" => (Fin 1 → ℂ)

example (hw : IsKahler w) (a p : X)
    (he : (chartAt V a).source = {p}ᶜ) (ht : (chartAt V a).target = univ)
    (hd : ∀ z, (kahlerVolume w hw).density (achart V a) z = (1 + ‖z 0‖ ^ 2)⁻¹ ^ 2) :
    kahlerMetricVolume hw = 2 * Real.pi :=
  fs_integral hw a p he ht hd

example (hw : IsKahler w) (a p : X)
    (he : (chartAt V a).source = {p}ᶜ) (ht : (chartAt V a).target = univ)
    (hd : ∀ z, (kahlerVolume w hw).density (achart V a) z = (1 + ‖z 0‖ ^ 2)⁻¹ ^ 2) :
    topPowerIntegral hw w = 2 * Real.pi :=
  fs_topPowerIntegral hw a p he ht hd

example (hw : IsKahler w) (a p : X)
    (he : (chartAt V a).source = {p}ᶜ) (ht : (chartAt V a).target = univ)
    (hg : ∀ z, metricMatrix w (achart V a) z 0 0 =
      (((1 + ‖z 0‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ)) :
    kahlerMetricVolume hw = 2 * Real.pi := by
  apply fs_integral hw a p he ht
  intro z
  have hz : z ∈ (chartAt V a).target := by rw [ht]; trivial
  rw [kahlerVolume_apply hw _ hz, Matrix.det_fin_one, hg]
  simp only [Nat.factorial_one,Nat.cast_one,one_mul,Complex.ofReal_re]

assert_no_sorry KAWA.fs_integral_euclidean
#print axioms KAWA.fs_integral_euclidean
assert_no_sorry KAWA.fs_integral
#print axioms KAWA.fs_integral
assert_no_sorry KAWA.fs_topPowerIntegral
#print axioms KAWA.fs_topPowerIntegral
