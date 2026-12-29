module

public import LeanGeometry.KahlerRicciFlow.LogTraceLaplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # KAWA Example 3.16, Fubini–Study potentials on the incidence charts

The two variables are a direction and a fiber coordinate. In the second
family the zero section is exceptional. The two pullbacks there have
complementary null spaces.
-/

public section
noncomputable section
namespace KAWA.Ruled

open Complex Filter
open scoped Topology ComplexConjugate ContDiff
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1400000

/-- Squared norm of the lift to the projective line. -/
@[expose] def baseD (z : V) : ℝ := 1 + ‖z 0‖ ^ 2

/-- Squared norm of the lift to the projective plane, up to coordinate permutation. -/
@[expose] def ambientD (j : Bool) (z : V) : ℝ :=
  if j then baseD z + ‖z 1‖ ^ 2 else 1 + baseD z * ‖z 1‖ ^ 2

theorem baseD_pos (z : V) : 0 < baseD z := by unfold baseD; positivity

theorem ambientD_pos (j : Bool) (z : V) : 0 < ambientD j z := by
  unfold ambientD baseD
  split <;> positivity

private theorem sq_smooth (i : Fin 2) (z : V) :
    ContDiffAt ℝ ∞ (fun y : V ↦ ‖y i‖ ^ 2) z :=
  ContDiffAt.norm_sq ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) i).contDiff.contDiffAt

theorem baseD_smooth (z : V) : ContDiffAt ℝ ∞ baseD z :=
  contDiffAt_const.add (sq_smooth 0 z)

theorem ambientD_smooth (j : Bool) (z : V) : ContDiffAt ℝ ∞ (ambientD j) z := by
  cases j
  · exact contDiffAt_const.add ((baseD_smooth z).mul (sq_smooth 1 z))
  · exact (baseD_smooth z).add (sq_smooth 1 z)

theorem log_baseD_smooth (z : V) : ContDiffAt ℝ ∞ (Real.log ∘ baseD) z :=
  (baseD_smooth z).log (baseD_pos z).ne'

theorem log_ambientD_smooth (j : Bool) (z : V) : ContDiffAt ℝ ∞ (Real.log ∘ ambientD j) z :=
  (ambientD_smooth j z).log (ambientD_pos j z).ne'

@[expose] def baseM (z : V) : Matrix (Fin 2) (Fin 2) ℂ :=
  leviMatrix (fderiv ℝ (fderiv ℝ (Real.log ∘ baseD)) z)

@[expose] def ambientM (j : Bool) (z : V) : Matrix (Fin 2) (Fin 2) ℂ :=
  leviMatrix (fderiv ℝ (fderiv ℝ (Real.log ∘ ambientD j)) z)

private def den (a b d : ℂ) (z : V) : ℂ :=
  1 + a * (conj (z 0) * z 0) + b * (conj (z 1) * z 1) +
    d * ((conj (z 0) * z 0) * (conj (z 1) * z 1))

private def grad (a b d : ℂ) (z : V) (k : Fin 2) : ℂ :=
  if k = 0 then conj (z 0) * (a + d * (conj (z 1) * z 1))
  else conj (z 1) * (b + d * (conj (z 0) * z 0))

private theorem grad_eq (a b d : ℂ) (z : V) (k : Fin 2) :
    wirtinger (den a b d) z (Pi.single k 1) = grad a b d z k := by
  let p (i : Fin 2) : V →L[ℝ] ℂ := ContinuousLinearMap.proj i
  let q (i : Fin 2) : V →L[ℝ] ℂ := conjCLE.toContinuousLinearMap.comp (p i)
  have h (i : Fin 2) := ((q i).hasFDerivAt (x := z)).mul (p i).hasFDerivAt
  have hd := ((((h 0).const_mul a).const_add 1).add ((h 1).const_mul b)).add
    (((h 0).mul (h 1)).const_mul d)
  rw [wirtinger]
  erw [hd.fderiv]
  fin_cases k <;>
    simp [p,q,grad,conj_I] <;> ring_nf <;> rw [I_sq] <;> ring

private theorem hess_entry (a d : ℂ) (z : V) (i j l : Fin 2) :
    wirtingerBar (fun w : V ↦ conj (w i) * (a + d * (conj (w j) * w j))) z (Pi.single l 1) =
      (if i = l then a + d * (conj (z j) * z j) else 0) +
      (if j = l then conj (z i) * d * z j else 0) := by
  let p (k : Fin 2) : V →L[ℝ] ℂ := ContinuousLinearMap.proj k
  let q (k : Fin 2) : V →L[ℝ] ℂ := conjCLE.toContinuousLinearMap.comp (p k)
  have h := ((q j).hasFDerivAt (x := z)).mul (p j).hasFDerivAt
  have hd := (q i).hasFDerivAt.mul ((h.const_mul d).const_add a)
  rw [wirtingerBar]
  erw [hd.fderiv]
  by_cases hi : i = l <;> by_cases hj : j = l <;>
    simp [p,q,hi,hj,conj_I] <;> ring_nf <;>
      simp only [I_sq] <;> ring

private def numer (a b d : ℂ) (z : V) (l k : Fin 2) : ℂ :=
  if l = k then
    if l = 0 then (a + d * (conj (z 1) * z 1)) * (1 + b * (conj (z 1) * z 1))
    else (b + d * (conj (z 0) * z 0)) * (1 + a * (conj (z 0) * z 0))
  else (d - a * b) * z l * conj (z k)

private theorem levi_entry {f : V → ℝ} {z : V} {a b d : ℝ} (hf : ContDiffAt ℝ ∞ f z)
    (hp : 0 < f z) (he : ∀ w : V, (f w : ℂ) = den a b d w) (l k : Fin 2) :
    leviMatrix (fderiv ℝ (fderiv ℝ (Real.log ∘ f)) z) l k =
      numer a b d z l k / (f z : ℂ) ^ 2 := by
  have h := leviMatrix_log_of_eventuallyEq (hf.of_le (by simp)) hp (Eventually.of_forall he) k l
  simp_rw [grad_eq] at h
  rw [h,he z]
  have hn : den a b d z ≠ 0 := he z ▸ ofReal_ne_zero.mpr hp.ne'
  field_simp
  fin_cases l <;> fin_cases k <;>
    simp [grad,hess_entry,numer,den] <;> ring

private theorem baseD_den (z : V) : (baseD z : ℂ) = den 1 0 0 z := by
  simp [baseD,den,conj_mul']

private theorem ambientD_den (j : Bool) (z : V) :
    (ambientD j z : ℂ) = den (if j then (1 : ℝ) else 0) 1 (if j then (0 : ℝ) else 1) z := by
  cases j <;> simp [ambientD,baseD,den,conj_mul']
  ring

theorem baseM_eq (z : V) : baseM z = Matrix.single 0 0 (((baseD z)⁻¹ ^ 2 : ℝ) : ℂ) := by
  refine Matrix.ext fun l k ↦ ?_
  have he (w : V) : (baseD w : ℂ) = den ((1 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ) w := by
    simpa using baseD_den w
  rw [baseM,levi_entry (baseD_smooth z) (baseD_pos z) he]
  fin_cases l <;> fin_cases k <;> simp [numer,inv_pow]

private theorem ambientM_eq (j : Bool) (z : V) (l k : Fin 2) :
    ambientM j z l k = numer (if j then (1 : ℝ) else 0) 1 (if j then (0 : ℝ) else 1)
      z l k / (ambientD j z : ℂ) ^ 2 := by
  have he (w : V) : (ambientD j w : ℂ) =
      den ((if j then 1 else 0 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((if j then 0 else 1 : ℝ) : ℂ) w := by
    cases j <;> simp_all [ambientD_den]
  have h := levi_entry (ambientD_smooth j z) (ambientD_pos j z) he l k
  cases j <;> simpa [ambientM] using h

theorem ambientM_00 (j : Bool) (z : V) :
    ambientM j z 0 0 =
      ((((if j then 1 else ‖z 1‖ ^ 2) * (1 + ‖z 1‖ ^ 2)) / ambientD j z ^ 2 : ℝ) : ℂ) := by
  cases j <;> simp [ambientM_eq,numer,conj_mul']

theorem ambientM_11 (j : Bool) (z : V) :
    ambientM j z 1 1 = ((baseD z / ambientD j z ^ 2 : ℝ) : ℂ) := by
  cases j <;> simp [ambientM_eq,numer,conj_mul',baseD]

theorem ambientM_01 (j : Bool) (z : V) :
    ambientM j z 0 1 =
      (if j then -1 else 1) * z 0 * conj (z 1) / (ambientD j z : ℂ) ^ 2 := by
  cases j <;> simp [ambientM_eq,numer]

theorem ambientM_10 (j : Bool) (z : V) :
    ambientM j z 1 0 =
      (if j then -1 else 1) * z 1 * conj (z 0) / (ambientD j z : ℂ) ^ 2 := by
  cases j <;> simp [ambientM_eq,numer]

theorem ambientM_exc (z : V) (h : z 1 = 0) : ambientM false z 0 0 = 0 := by
  simp [ambientM_00,h]

theorem ambientM_det (j : Bool) (z : V) :
    (ambientM j z).det = (((if j then 1 else ‖z 1‖ ^ 2) / ambientD j z ^ 3 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two,ambientM_00,ambientM_11,ambientM_01,ambientM_10]
  have hn : (ambientD j z : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ambientD_pos j z).ne'
  simp only [ofReal_div,ofReal_pow]
  field_simp
  cases j <;> simp [ambientD,baseD,← conj_mul'] <;> ring

end KAWA.Ruled
