module

public import ProductForms
import Mathlib.Tactic.Ring

/-! # The Ricci form of the product of two projective lines, KAWA Example 3.15 -/

public section
noncomputable section
namespace KAWA.SphereProduct

open Matrix Complex Set
open scoped Manifold ContDiff ComplexOrder

local notation "S" => (OnePoint ℂ × OnePoint ℂ)
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1100000

/-- The logarithmic determinant of a weighted product is a constant
minus twice the sum of the local Fubini–Study potentials. -/
private theorem product_log_det {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (e : Chart 2 S) (z : V) :
    Real.log (metricMatrix (r • fsPull 0 + s • fsPull 1) e z).det.re =
      Real.log (r * s) + (-2 : ℝ) *
        (Real.log (1 + ‖z 0‖ ^ 2) + Real.log (1 + ‖z 1‖ ^ 2)) := by
  rw [product_det, Real.log_mul (mul_pos hr hs).ne' (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow,
    Real.log_inv, Real.log_inv]
  push_cast
  ring

/-- Independent constant rescalings of the factors preserve the Ricci form. -/
theorem product_ricci {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ricciForm (r • fsPull 0 + s • fsPull 1) (product_kahler hr hs) =
      (2 : ℝ) • (fsPull 0 + fsPull 1) := by
  apply closedForm_ext
  intro e z hz
  let g := fun (i : Fin 2) (w : V) ↦ Real.log (1 + ‖w i‖ ^ 2)
  have hg (i : Fin 2) : ContDiffAt ℝ 2 (g i) z := by
    have hd : ContDiffAt ℝ ∞ (fun w : V ↦ ‖w i‖ ^ 2) z :=
      (curve_norm_sq_smooth (coord i z)).comp z
        ((coordL i).contDiff.contDiffAt.restrict_scalars ℝ)
    exact (contDiffAt_const.add (hd.of_le (by simp))).log (by positivity)
  have he : (fun w ↦ Real.log (metricMatrix (r • fsPull 0 + s • fsPull 1) e w).det.re) =
      (fun w ↦ Real.log (r * s) + ((-2 : ℝ) • (g 0 + g 1)) w) :=
    funext (product_log_det hr hs e)
  rw [ricciForm_apply _ e hz, he, localDDC_const_add]
  change -localDDC ((-2 : ℝ) • (g 0 + g 1)) z =
    (2 : ℝ) • ((fsPull 0).val e z + (fsPull 1).val e z)
  rw [fsPull_local, fsPull_local, localDDC, extDeriv_dC_smul, extDeriv_dC_add (hg 0) (hg 1),
    neg_smul, neg_neg]

/-- Einstein constant 2 in the convention of the lecture. -/
theorem prod_ricci :
    ricciForm (fsPull 0 + fsPull 1) prod_kahler = (2 : ℝ) • (fsPull 0 + fsPull 1) := by
  simpa only [one_smul] using product_ricci zero_lt_one zero_lt_one

end KAWA.SphereProduct
