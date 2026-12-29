module

public import ProductAtlas
public import LeanGeometry.Geometry.Kahler.ChernSymmetry
public import LeanGeometry.Geometry.Kahler.MetricConjugate
public import LeanGeometry.Geometry.Kahler.MetricLogDerivative
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Holomorphicity of the mixed coefficient on the product

KAWA Example 3.15, pp. 24–25. For a closed real (1,1) form with vanishing
first diagonal coefficient the antiholomorphic derivative of its mixed
coefficient in the first coordinate vanishes. This argument uses no
positivity hypothesis.
-/

public section
noncomputable section
namespace KAWA.SphereProduct
open Filter Set Complex Matrix
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology
local notation "P" => OnePoint ℂ
local notation "S" => (OnePoint ℂ × OnePoint ℂ)
local notation "V" => (Fin 2 → ℂ)
local notation "U" => (Fin 1 → ℂ)
set_option maxHeartbeats 1000000

private theorem first_diagonal_const {a : ↥(closedForms 2 S)} (e : Chart 2 S)
    (h : ∀ z, metricMatrix a e z 0 0 = 0) (z v : V) :
    fderiv ℝ (metricMatrix a e) z v 0 0 = 0 := by
  have hz : z ∈ e.val.target := by rw [target_eq]; exact mem_univ _
  have hd := (metricMatrix_smooth a e hz).differentiableAt (by simp)
  rw [← fderiv_matrix_entry_apply hd, show (fun x ↦ metricMatrix a e x 0 0) =
    fun _ ↦ (0 : ℂ) from funext h]
  simp

theorem cross_cauchy_riemann {a : ↥(closedForms 2 S)} (e : Chart 2 S)
    (h : ∀ z, metricMatrix a e z 0 0 = 0) (z : V) :
    fderiv ℝ (metricMatrix a e) z (I • Pi.single 0 1) 1 0 =
      I * fderiv ℝ (metricMatrix a e) z (Pi.single 0 1) 1 0 := by
  have hz : z ∈ e.val.target := by rw [target_eq]; exact mem_univ _
  have he : wirtingerBar (metricMatrix a e) z (Pi.single 0 1) 1 0 = 0 := by
    rw [metricMatrix_wirtingerBar a e hz, conjTranspose_apply,
      metricMatrix_wirtinger_symm a e hz]
    simp only [wirtinger,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    erw [first_diagonal_const e h z,first_diagonal_const e h z]
    simp
  simp only [wirtingerBar,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,
    mul_eq_zero,inv_eq_zero,OfNat.ofNat_ne_zero, false_or] at he
  have hh := congrArg (I * ·) he
  rw [mul_add, ← mul_assoc, I_mul_I,neg_one_mul,mul_zero, ← sub_eq_add_neg,
    sub_eq_zero] at hh
  exact hh.symm

private theorem line_derivative (x y : ℂ) :
    HasFDerivAt (fun t : ℂ ↦ ![t,y]) (ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℂ) 0) x := by
  let L := ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℂ) 0
  have he : (fun t : ℂ ↦ ![t,y]) = fun t ↦ L t + ![0,y] := by
    funext t i
    fin_cases i <;> simp [L]
  rw [he]
  exact L.hasFDerivAt.add_const _

/-- The (1,0) matrix entry is entire in the first coordinate. -/
theorem cross_entire {a : ↥(closedForms 2 S)} (e : Chart 2 S)
    (h : ∀ z, metricMatrix a e z 0 0 = 0) (y : ℂ) :
    Differentiable ℂ (fun t : ℂ ↦ metricMatrix a e ![t,y] 1 0) := by
  intro x
  let z := ![x,y]
  have hz : z ∈ e.val.target := by rw [target_eq]; exact mem_univ _
  have hA := (metricMatrix_smooth a e hz).differentiableAt (by simp)
  have hd := (metricMatrix_entry_smooth a e hz 1 0).differentiableAt (by simp)
  have hf := hd.hasFDerivAt.comp (f := fun t : ℂ ↦ ![t,y]) x (line_derivative x y)
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨hf.differentiableAt,?_⟩
  have hv (v : ℂ) : fderiv ℝ (fun t : ℂ ↦ metricMatrix a e ![t,y] 1 0) x v =
      fderiv ℝ (metricMatrix a e) z (Pi.single 0 v) 1 0 := by
    rw [← fderiv_matrix_entry_apply hA]
    exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) hf.fderiv
  rw [hv,hv,smul_eq_mul]
  have hI : (Pi.single 0 I : V) = I • (Pi.single 0 1 : V) := by
    funext i
    fin_cases i <;> simp
  rw [hI]
  exact cross_cauchy_riemann e h z

end KAWA.SphereProduct
