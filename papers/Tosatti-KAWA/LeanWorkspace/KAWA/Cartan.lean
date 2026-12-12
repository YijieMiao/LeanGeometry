module

public import LeanWorkspace.KAWA.ExactForms
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Cartan's formula for closed two-forms in KAWA §2.1

Contracting a closed two-form with a vector field gives a one-form. Its
exterior derivative is the sum of a directional derivative of the two-form
and the two terms where the derivative lands on the vector field.
-/

public section
namespace KAWA

open ContinuousAlternatingMap Filter
open scoped Topology

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w : E → E [⋀^Fin 2]→L[ℝ] ℝ} {U : E → E} {z : E}

private theorem two_swap (A : E [⋀^Fin 2]→L[ℝ] ℝ) (v p : E) :
    A ![v, p] = -A ![p, v] := by
  have h := A.toAlternatingMap.map_swap ![p, v] (show (0 : Fin 2) ≠ 1 by decide)
  rw [show (![p, v] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![v, p] by
    funext i
    fin_cases i <;> simp] at h
  exact h

private theorem closed_two_form_identity (hc : extDeriv w z = 0) (u v p : E) :
    fderiv ℝ w z u ![v, p] + -fderiv ℝ w z v ![u, p] +
      fderiv ℝ w z p ![u, v] = 0 := by
  have h := DFunLike.congr_fun hc ![u, v, p]
  rw [extDeriv, alternatizeUncurryFin_apply, Fin.sum_univ_three] at h
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have h0 : (0 : Fin 3).removeNth ![u, v, p] = ![v, p] := by
    funext i
    fin_cases i <;> rfl
  have h1 : (1 : Fin 3).removeNth ![u, v, p] = ![u, p] := by
    funext i
    fin_cases i <;> rfl
  have h2 : (2 : Fin 3).removeNth ![u, v, p] = ![u, v] := by
    funext i
    fin_cases i <;> rfl
  rw [h0, h1, h2, show (2 : Fin 3).val = 2 by rfl, neg_one_sq, one_smul] at h
  exact h

/-- Cartan's formula for a closed real two-form at a point, in coordinates. -/
theorem extDeriv_contraction_closed (hw : DifferentiableAt ℝ w z)
    (hc : extDeriv w z = 0) (hU : DifferentiableAt ℝ U z) (v p : E) :
    extDeriv (fun y ↦ (w y).curryLeft (U y)) z ![v, p] =
      fderiv ℝ w z (U z) ![v, p] + w z ![fderiv ℝ U z v, p] +
        w z ![v, fderiv ℝ U z p] := by
  let C := (curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 1)).toContinuousLinearMap
  have hd := (C.hasFDerivAt.comp z hw.hasFDerivAt).clm_apply hU.hasFDerivAt
  change extDeriv (fun y ↦ (C ∘ w) y (U y)) z ![v, p] = _
  rw [extDeriv, hd.fderiv, alternatizeUncurryFin_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0 : (0 : Fin 2).removeNth ![v, p] = ![p] := by
    funext i
    fin_cases i
    rfl
  have h1 : (1 : Fin 2).removeNth ![v, p] = ![v] := by
    funext i
    fin_cases i
    rfl
  rw [h0, h1]
  change (w z ![fderiv ℝ U z v, p] + fderiv ℝ w z v ![U z, p]) +
    -(w z ![fderiv ℝ U z p, v] + fderiv ℝ w z p ![U z, v]) = _
  rw [two_swap _ (fderiv ℝ U z p) v]
  linarith only [closed_two_form_identity hc (U z) v p]

end NormedSpace

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

/-- The coordinate formula for the exterior derivative of a global primitive
represented locally by contraction. The chosen vector field need only be
defined smoothly near the point in this chart. -/
theorem chart_cartan_identity (w : ↥(closedForms n X)) (b : ↥(smoothOneForms n X))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) {U : V → V}
    (hU : DifferentiableAt ℝ U z)
    (hb : b.val e =ᶠ[𝓝 z] fun y ↦ (w.val e y).curryLeft (U y)) (v p : V) :
    extDeriv (b.val e) z ![v, p] =
      fderiv ℝ (w.val e) z (U z) ![v, p] + w.val e z ![fderiv ℝ U z v, p] +
        w.val e z ![v, fderiv ℝ U z p] := by
  rw [hb.extDeriv_eq]
  exact extDeriv_contraction_closed ((w.property.2.1 e z hz).1.differentiableAt (by simp))
    (w.property.2.1 e z hz).2.1 hU v p

end KAWA
