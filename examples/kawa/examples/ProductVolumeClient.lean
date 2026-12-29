module

import ProductVolume
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.FinCases

noncomputable section
namespace KAWA.SphereProduct

local notation "S" => (OnePoint ℂ × OnePoint ℂ)
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8

assert_no_sorry KAWA.SphereProduct.product_top_integral
#print axioms KAWA.SphereProduct.product_top_integral
assert_no_sorry KAWA.SphereProduct.vol_eq
#print axioms KAWA.SphereProduct.vol_eq

example (r s : ℝ) :
    topPowerIntegral prod_kahler (r • fsPull 0 + s • fsPull 1) =
      r * s * topPowerIntegral prod_kahler (fsPull 0 + fsPull 1) :=
  product_top_integral r s

example {a : ↥(closedForms 2 S)} (ha : IsKahler a) {r s : ℝ}
    (hc : classOf 2 S a = r • classOf 2 S (fsPull 0) + s • classOf 2 S (fsPull 1)) :
    kahlerMetricVolume ha = r * s * kahlerMetricVolume prod_kahler :=
  vol_eq ha hc

example {a : ↥(closedForms 2 S)} (ha : IsKahler a) {r s : ℝ}
    (hc : classOf 2 S a = r • classOf 2 S (fsPull 0) + s • classOf 2 S (fsPull 1)) :
    0 < r * s := by
  have h := kahlerMetricVolume_pos ha
  rw [vol_eq ha hc] at h
  exact (mul_pos_iff_of_pos_right (kahlerMetricVolume_pos prod_kahler)).mp h

example (i : Fin 2) : topPowerIntegral prod_kahler (fsPull i) = 0 := by
  fin_cases i
  · simpa using product_top_integral 1 0
  · simpa using product_top_integral 0 1

end KAWA.SphereProduct
