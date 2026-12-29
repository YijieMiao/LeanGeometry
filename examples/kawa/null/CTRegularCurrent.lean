module

public import CTRegularOrder
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Positive currents of bidegree (1,1) in a complex chart

In the real description, a degree-two current is a distribution valued in
alternating real two-forms. Type (1,1) means invariance under the complex
structure. Positivity is tested against nonnegative scalar test functions
and constant complex lines. Polarization gives order zero for every component.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric TopologicalSpace MeasureTheory ContinuousAlternatingMap
open scoped ContDiff BoundedContinuousFunction Distributions

namespace KAWA.LocalRegularization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
local notation "W" => (E [⋀^Fin 2]→L[ℝ] ℝ)

/-- The underlying continuous bilinear form of an alternating two-form. -/
def pair : W →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  let d : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
    (ofSubsingletonLIE (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  (d.postcomp E).comp (curryLeftLI (n := 1)).toContinuousLinearMap

theorem pair_apply (A : W) (v w : E) : pair A v w = A ![v, w] := by
  change A (Matrix.vecCons v (fun _ : Fin 1 ↦ w)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem tuple_eq (z : Fin 2 → E) : z = ![z 0, z 1] := by
  funext i
  fin_cases i <;> rfl

theorem pair_injective : Function.Injective (pair (E := E)) := by
  intro A B h
  ext z
  rw [tuple_eq z, ← pair_apply, ← pair_apply, h]

theorem contDiff_form [FiniteDimensional ℝ E] {F : E → W}
    (hF : ∀ v w, ContDiff ℝ ∞ (fun x ↦ F x ![v, w])) :
    ContDiff ℝ ∞ F := by
  have h : ContDiff ℝ ∞ (fun x ↦ pair (F x)) := by
    apply contDiff_clm_apply_iff.mpr
    intro v
    apply contDiff_clm_apply_iff.mpr
    intro w
    simp_rw [pair_apply]
    exact hF v w
  obtain ⟨g, hg⟩ := (pair (E := E)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr pair_injective)
  have heq : F = (LinearMap.toContinuousLinearMap g) ∘ (fun x ↦ pair (F x)) := by
    funext x
    exact (LinearMap.congr_fun hg (F x)).symm
  exact heq.symm ▸ (LinearMap.toContinuousLinearMap g).contDiff.comp h

theorem pair_skew (A : W) (v w : E) : pair A w v = -pair A v w := by
  rw [pair_apply, pair_apply]
  have h := A.toAlternatingMap.map_swap ![v, w] (show (0 : Fin 2) ≠ 1 by decide)
  rw [show (![v, w] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![w, v] by
    funext i
    fin_cases i <;> simp] at h
  exact h

/-- A positive real (1,1) current on the chart Ω. No regularity beyond
distributional continuity and positivity is part of this definition. -/
structure PositiveCurrent (Ω : Opens E) (J : E →ₗ[ℝ] E) where
  square : ∀ v, J (J v) = -v
  act : 𝓓(Ω, ℝ) →L[ℝ] W
  invariant : ∀ φ v w, act φ ![J v, J w] = act φ ![v, w]
  positive : ∀ φ : 𝓓(Ω, ℝ), (∀ y, 0 ≤ φ y) → ∀ v, 0 ≤ act φ ![v, J v]

namespace PositiveCurrent

variable {J : E →ₗ[ℝ] E} (T : PositiveCurrent Ω J)

/-- The signed sum of the distributional derivatives in the exterior derivative.
The overall minus sign from integration by parts drops out in the zero equation. -/
def IsClosed : Prop :=
  ∀ (φ : 𝓓(Ω, ℝ)) (v : Fin 3 → E),
    ∑ i : Fin 3, (-1) ^ i.val • T.act (TestFunction.lineDerivCLM ℝ (v i) φ)
      (i.removeNth v) = (0 : ℝ)

theorem polarization (φ : 𝓓(Ω, ℝ)) (v w : E) :
    T.act φ ![v, w] = (1 / 2 : ℝ) *
      (T.act φ ![v, J v] + T.act φ ![w, J w] - T.act φ ![v + J w, J (v + J w)]) := by
  have hi := T.invariant φ w v
  simp only [← pair_apply] at hi ⊢
  simp only [map_add, T.square, map_neg, _root_.add_apply, hi]
  rw [pair_skew _ v w, pair_skew _ w (J w)]
  ring

/-- A locally uniform extension of any coefficient, derived from the diagonal
positive distributions. -/
theorem exists_coefficient_extension (χ : 𝓓(Ω, ℝ)) (hχ : ∀ y, 0 ≤ χ y) (z : Fin 2 → E) :
    ∃ L : (E →ᵇ ℝ) →L[ℝ] ℝ, ∀ ψ : 𝓓((⊤ : Opens E), ℝ),
      L (TestFunction.toBoundedContinuousFunctionCLM ℝ ψ) = T.act (cut χ ψ) z := by
  have hdiag (u : E) : ∃ L : (E →ᵇ ℝ) →L[ℝ] ℝ, ∀ ψ : 𝓓((⊤ : Opens E), ℝ),
      L (TestFunction.toBoundedContinuousFunctionCLM ℝ ψ) = T.act (cut χ ψ) ![u, J u] :=
    exists_extension_of_positive ((ContinuousAlternatingMap.apply ℝ E ℝ ![u, J u]).comp T.act)
      (fun φ hφ ↦ T.positive φ hφ u) χ hχ
  obtain ⟨Lv, hv⟩ := hdiag (z 0)
  obtain ⟨Lw, hw⟩ := hdiag (z 1)
  obtain ⟨Lvw, hvw⟩ := hdiag (z 0 + J (z 1))
  refine ⟨(1 / 2 : ℝ) • (Lv + Lw - Lvw), fun ψ ↦ ?_⟩
  simp only [_root_.smul_apply, _root_.sub_apply,
    _root_.add_apply, smul_eq_mul, hv, hw, hvw]
  exact (T.polarization (cut χ ψ) (z 0) (z 1)).symm.trans
    (congrArg (T.act (cut χ ψ)) (tuple_eq z).symm)

end PositiveCurrent
end KAWA.LocalRegularization
