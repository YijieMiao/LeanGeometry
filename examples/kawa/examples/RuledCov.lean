module

public import LeanGeometry.Geometry.Complex.Cartan
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # A relative Poincaré formula for a smooth closed two-form along linear fibers -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


open ContinuousAlternatingMap MeasureTheory
local notation "Λ₁" => (V [⋀^Fin 1]→L[ℝ] ℝ)
local notation "Λ₂" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "EndR" => (V →L[ℝ] V)

local notation "Cov" => (V →L[ℝ] ℝ)

@[expose] def singleCov : Cov ≃ₗᵢ[ℝ] Λ₁ := ofSubsingletonLIE (0 : Fin 1)

@[expose] def dualPair : Λ₂ →L[ℝ] V →L[ℝ] Cov :=
  ((ContinuousLinearMap.compL ℝ V Λ₁ Cov)
    singleCov.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (curryLeftLI (𝕜 := ℝ) (E := V) (F := ℝ) (n := 1)).toContinuousLinearMap

theorem dualPair_apply (w : Λ₂) (u v : V) : dualPair w u v = w ![u,v] := by
  change w (Fin.cons u (fun _ : Fin 1 ↦ v)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem singleCov_deriv {f : V → Cov} {z : V} (h : DifferentiableAt ℝ f z) (u v : V) :
    extDeriv (singleCov ∘ f) z ![u,v] = fderiv ℝ f z u v - fderiv ℝ f z v u := by
  have hd := singleCov.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z
    h.hasFDerivAt
  change extDeriv (⇑singleCov.toContinuousLinearEquiv.toContinuousLinearMap ∘ f) z ![u,v] = _
  rw [extDeriv,hd.fderiv,alternatizeUncurryFin_apply,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul,sub_eq_add_neg]
  rfl

theorem pair_swap (w : Λ₂) (u v : V) : dualPair w u v = -dualPair w v u := by
  rw [dualPair_apply,dualPair_apply]
  have h := w.toAlternatingMap.map_swap ![v,u] (show (0 : Fin 2) ≠ 1 by decide)
  rw [show (![v,u] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![u,v] by
    funext i; fin_cases i <;> simp] at h
  exact h

theorem pair_closed {w : V → Λ₂} {z : V} (hc : extDeriv w z = 0) (u v p : V) :
    dualPair (fderiv ℝ w z u) v p - dualPair (fderiv ℝ w z v) u p +
      dualPair (fderiv ℝ w z p) u v = 0 := by
  have h := DFunLike.congr_fun hc ![u,v,p]
  rw [extDeriv,alternatizeUncurryFin_apply,Fin.sum_univ_three] at h
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul,
    Matrix.cons_val_zero,Matrix.cons_val_one,show (2 : Fin 3).val = 2 by rfl,
    neg_one_sq] at h
  rw [show (0 : Fin 3).removeNth ![u,v,p] = ![v,p] by funext i; fin_cases i <;> rfl,
    show (1 : Fin 3).removeNth ![u,v,p] = ![u,p] by funext i; fin_cases i <;> rfl,
    show (2 : Fin 3).removeNth ![u,v,p] = ![u,v] by funext i; fin_cases i <;> rfl] at h
  rw [dualPair_apply,dualPair_apply,dualPair_apply,sub_eq_add_neg]
  exact h

end KAWA.Ruled
