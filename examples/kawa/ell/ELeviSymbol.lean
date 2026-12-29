module

public import ELogSymbol
public import ShiftCoordinates
public import ComplexSymbol
import all ComplexSymbol
import all JetTransfer
import all LeanGeometry.KahlerRicciFlow.ScalarEvolution

/-! # Real coordinates for the Levi projection and its elliptic contraction -/

public section
namespace KAWA.Elliptic
open scoped ComplexOrder Matrix.Norms.Elementwise ContDiff
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 5

variable {m n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => (Fin n → ℂ)
local notation "H" => (E →L[ℝ] E →L[ℝ] ℝ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- Transform a real bilinear form by the chart coordinate equivalence,
then project to its Levi matrix. -/
noncomputable def realLevi (L : E ≃L[ℝ] V) : H →L[ℝ] Mat :=
  (KAWA.leviCLM n).comp (KAWA.Cutoff.pullJet L)

/-- The Levi projection of the Hessian in real coordinates gives the
complex Hessian of the original function in the chart. -/
theorem realLevi_comp (L : E ≃L[ℝ] V) (w : V → ℝ) (z : E) :
    realLevi L (fderiv ℝ (fderiv ℝ (w ∘ L)) z) =
      leviMatrix (fderiv ℝ (fderiv ℝ w) (L z)) := by
  have h := KAWA.Cutoff.pullJet_hessian L (w ∘ L) z
  have he : (w ∘ L) ∘ L.symm = w := by
    funext y
    rw [Function.comp_apply, Function.comp_apply, L.apply_symm_apply]
  rw [he] at h
  exact congrArg leviMatrix h

/-- The real coefficient matrix acts on every bilinear form, including
directions which need not themselves be Hessians. -/
theorem realLevi_trace (L : E ≃L[ℝ] V) (A : Mat) (B : H) :
    (A⁻¹ * realLevi L B).trace.re =
      ∑ i, ∑ j, complexHeatMatrix L A i j *
        B (EuclideanSpace.basisFun (Fin m) ℝ i) (EuclideanSpace.basisFun (Fin m) ℝ j) := by
  refine (KAWA.complexContract_eq_sum L A (KAWA.Cutoff.pullJet L B)).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg (_ * ·) ?_
  change B (L.symm (L _)) (L.symm (L _)) = _
  rw [L.symm_apply_apply, L.symm_apply_apply]

end KAWA.Elliptic
