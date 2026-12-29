module

public import LeanGeometry.KahlerRicciFlow.LogTraceLaplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Local potentials for Tosatti's KAWA Examples 3.12–3.14 -/

public section
noncomputable section
namespace KAWA

open Complex Filter
open scoped Topology ComplexConjugate
local notation "V" => (Fin 1 → ℂ)

private theorem curve_wirtinger (b a : ℂ) (z : V) :
    wirtinger (fun w : V ↦ b + a * (conj (w 0) * (w 0))) z (Pi.single 0 1) =
      a * conj (z 0) := by
  let p : V →L[ℝ] ℂ := ContinuousLinearMap.proj 0
  let q : V →L[ℝ] ℂ := conjCLE.toContinuousLinearMap.comp p
  have h : HasFDerivAt (fun w : V ↦ b + a * (conj (w 0) * (w 0)))
      (a • ((q z) • p + p z • q)) z :=
    ((q.hasFDerivAt.mul p.hasFDerivAt).const_mul a).const_add b
  rw [wirtinger, h.fderiv]
  simp only [q, p, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.proj_apply, conjCLE_apply, _root_.add_apply, _root_.smul_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, map_mul, conj_I, map_one]
  ring_nf
  rw [I_sq]
  ring

private theorem curve_wirtingerBar (a : ℂ) (z : V) :
    wirtingerBar (fun w : V ↦ a * conj (w 0)) z (Pi.single 0 1) = a := by
  let p : V →L[ℝ] ℂ := ContinuousLinearMap.proj 0
  let q : V →L[ℝ] ℂ := conjCLE.toContinuousLinearMap.comp p
  have h : HasFDerivAt (fun w : V ↦ a * conj (w 0)) (a • q) z :=
    q.hasFDerivAt.const_mul a
  rw [wirtingerBar, h.fderiv]
  simp only [q, p, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.proj_apply, conjCLE_apply, _root_.smul_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, map_mul, conj_I, map_one]
  ring_nf
  rw [I_sq]
  ring

private theorem smooth_normSq (z : V) :
    ContDiffAt ℝ 2 (fun w : V ↦ ‖w 0‖ ^ 2) z :=
  ContDiffAt.norm_sq ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0).contDiff.contDiffAt

/-- The parameter a = 1 gives the Fubini–Study coefficient. At a = −1,
negating the displayed potential gives the disk metric of Example 3.14. -/
theorem curve_levi (a : ℝ) (z : V) (hz : 0 < 1 + a * ‖z 0‖ ^ 2) :
    leviMatrix (fderiv ℝ (fderiv ℝ (fun w : V ↦ Real.log (1 + a * ‖w 0‖ ^ 2))) z) 0 0 =
      ((a * (1 + a * ‖z 0‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) := by
  let f : V → ℝ := fun w ↦ 1 + a * ‖w 0‖ ^ 2
  let g : V → ℂ := fun w ↦ 1 + (a : ℂ) * (conj (w 0) * (w 0))
  have hf : ContDiffAt ℝ 2 f z := contDiffAt_const.add (contDiffAt_const.mul (smooth_normSq z))
  have he : ∀ w : V, (f w : ℂ) = g w := by
    intro w
    simp only [f, g, ofReal_add, ofReal_mul, ofReal_one, conj_mul', ofReal_pow]
  have h := leviMatrix_log_of_eventuallyEq hf hz (Eventually.of_forall he) 0 0
  have he' : (fun w ↦ wirtinger g w (Pi.single 0 1)) =
      (fun w ↦ (a : ℂ) * conj (w 0)) := funext (curve_wirtinger 1 a)
  rw [he', curve_wirtingerBar, show wirtinger g z (Pi.single 0 1) = _ from
    curve_wirtinger 1 a z, ← he] at h
  refine h.trans ?_
  have hn : (f z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz.ne'
  change _ = ((a * (f z)⁻¹ ^ 2 : ℝ) : ℂ)
  rw [star_def, map_mul, conj_ofReal, conj_conj, ofReal_mul, ofReal_pow, ofReal_inv]
  have hprod : (a : ℂ) * conj (z 0) * ((a : ℂ) * z 0) =
      (a : ℂ) * ((f z : ℂ) - 1) := by
    rw [he]
    unfold g
    ring
  rw [hprod]
  field_simp
  ring

/-- The standard Euclidean potential has Levi coefficient one. -/
theorem flat_levi (z : V) :
    leviMatrix (fderiv ℝ (fderiv ℝ (fun w : V ↦ ‖w 0‖ ^ 2)) z) 0 0 = 1 := by
  have he : (fun w : V ↦ wirtinger (fun y : V ↦ ((‖y 0‖ ^ 2 : ℝ) : ℂ)) w
      (Pi.single 0 1)) = (fun w : V ↦ (1 : ℂ) * conj (w 0)) := by
    funext w
    simpa only [zero_add, one_mul, conj_mul', ofReal_pow] using curve_wirtinger 0 1 w
  rw [leviMatrix_eq_wirtingerBar_wirtinger (smooth_normSq z), he, curve_wirtingerBar]

end KAWA
