module

public import ProductRicci
public import LeanGeometry.Geometry.Kahler.VolumeRigidity

/-! # The intersection polynomial and volume for KAWA Example 3.15 -/

public section
noncomputable section
namespace KAWA.SphereProduct

open MeasureTheory
local notation "S" => (OnePoint ℂ × OnePoint ℂ)
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8

/-- The product formula remains valid for signed coefficients and on the boundary. -/
theorem product_top_integral (r s : ℝ) :
    topPowerIntegral prod_kahler (r • fsPull 0 + s • fsPull 1) =
      r * s * topPowerIntegral prod_kahler (fsPull 0 + fsPull 1) := by
  have hd (e : Chart 2 S) (z : V) :
      (metricMatrix (r • fsPull 0 + s • fsPull 1) e z).det.re =
        r * s * (metricMatrix (fsPull 0 + fsPull 1) e z).det.re := by
    have h := product_det 1 1 e z
    simp only [one_smul, one_mul] at h
    rw [product_det, h]
  have he : relativeDet prod_kahler (r • fsPull 0 + s • fsPull 1) =
      fun x ↦ r * s * relativeDet prod_kahler (fsPull 0 + fsPull 1) x := by
    funext x
    rw [relativeDet, relativeDet, hd, mul_div_assoc]
  rw [topPowerIntegral, topPowerIntegral, he, integral_const_mul, mul_left_comm]

/-- The metric itself need not be a product. Only its cohomology class is prescribed. -/
theorem vol_eq {a : ↥(closedForms 2 S)} (ha : IsKahler a) {r s : ℝ}
    (hc : classOf 2 S a = r • classOf 2 S (fsPull 0) + s • classOf 2 S (fsPull 1)) :
    kahlerMetricVolume ha = r * s * kahlerMetricVolume prod_kahler := by
  have h : classOf 2 S a = classOf 2 S (r • fsPull 0 + s • fsPull 1) := by
    rw [map_add, map_smul, map_smul]
    exact hc
  have he := topPowerIntegral_eq_of_class_eq prod_kahler h
  rw [product_top_integral, topPowerIntegral_eq_volume prod_kahler ha,
    topPowerIntegral_eq_volume prod_kahler prod_kahler, mul_left_comm (r * s)] at he
  exact mul_left_cancel₀ (factorial_pos_real 2).ne' he

end KAWA.SphereProduct
