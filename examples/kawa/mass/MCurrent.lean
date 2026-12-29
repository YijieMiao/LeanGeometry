module

public import MProbePair
public import CTRegularCurrent
import MPositive
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases

/-!
# A positive current on each chart from a positive functional on tests

Polarization reduces continuity of each coefficient to positivity on
scalar test functions. No continuity of the original functional or of
the positivity-preserving change of scalar test function is assumed.
-/

public section
noncomputable section
namespace KAWA.Mass
open Complex
open scoped Manifold ContDiff Distributions

/-- The complex structure on the real chart model. -/
@[expose] def imag (n : ℕ) : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) where
  toFun v := I • v
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _

theorem imag_apply (n : ℕ) (v : Fin n → ℂ) : imag n v = I • v := rfl

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "W" => (E [⋀^Fin 2]→L[ℝ] ℝ)

private theorem continuous_two_form (f : E [⋀^Fin 2]→ₗ[ℝ] ℝ) : Continuous f := by
  let e : ((Fin 1 → E) →ₘₗ[ℝ] ℝ) →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    (MultilinearMap.ofSubsingletonₗ ℝ (RingHom.id ℝ) E ℝ (0 : Fin 1)).symm.toLinearMap
  let g : E →ₗ[ℝ] E →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (e.comp f.toMultilinearMap.curryLeft)
  have he : (fun z : Fin 2 → E ↦ g (z 0) (z 1)) = f := by
    funext z
    change f (Fin.cons (z 0) (fun _ : Fin 1 ↦ z 1)) = f z
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [← he]
  exact (g.continuous_of_finiteDimensional.comp (continuous_apply 0)).clm_apply
    (continuous_apply 1)

private theorem continuous_of_components {Y : Type*} [TopologicalSpace Y] (F : Y → W)
    (h : ∀ v w, Continuous (fun y ↦ F y ![v, w])) : Continuous F := by
  have hc : Continuous (fun y ↦ LocalRegularization.pair (F y)) := by
    apply continuous_clm_apply.mpr
    intro v
    apply continuous_clm_apply.mpr
    intro w
    simp_rw [LocalRegularization.pair_apply]
    exact h v w
  obtain ⟨g, hg⟩ := (LocalRegularization.pair (E := E)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr LocalRegularization.pair_injective)
  have he : F = g ∘ (fun y ↦ LocalRegularization.pair (F y)) := by
    funext y
    exact (LinearMap.congr_fun hg (F y)).symm
  exact he.symm ▸ g.continuous_of_finiteDimensional.comp hc

end Continuity

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
variable (e : Chart n X)
local notation "V" => (Fin n → ℂ)

private theorem exists_probe_form (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ)) (a : ↥(closedForms n X)) (x : X) :
    ∃ b : V [⋀^Fin 2]→L[ℝ] ℝ, ∀ v : Fin 2 → V, probePair e (v 0) (v 1) φ a x = b v := by
  by_cases hx : x ∈ e.val.source
  · refine ⟨φ (e.val x) • a.val e (e.val x), fun v ↦ ?_⟩
    rw [probePair_apply e _ _ φ a hx, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, ← LocalRegularization.tuple_eq v]
  · exact ⟨0, fun v ↦ probePair_eq_zero e (v 0) (v 1) φ a hx⟩

private def probeForm (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ)) : V [⋀^Fin 2]→ₗ[ℝ] Test n X where
  toFun v := probePair e (v 0) (v 1) φ
  map_update_add' := by
    intro _ v i u w
    refine LinearMap.ext fun a ↦ ContMDiffMap.ext fun x ↦ ?_
    obtain ⟨b, hb⟩ := exists_probe_form e φ a x
    exact (hb _).trans ((b.map_update_add v i u w).trans (congrArg₂ (· + ·) (hb _) (hb _)).symm)
  map_update_smul' := by
    intro _ v i c u
    refine LinearMap.ext fun a ↦ ContMDiffMap.ext fun x ↦ ?_
    obtain ⟨b, hb⟩ := exists_probe_form e φ a x
    exact (hb _).trans ((b.map_update_smul v i c u).trans (congrArg (c • ·) (hb _)).symm)
  map_eq_zero_of_eq' := by
    intro v i j h hij
    refine LinearMap.ext fun a ↦ ContMDiffMap.ext fun x ↦ ?_
    obtain ⟨b, hb⟩ := exists_probe_form e φ a x
    exact (hb v).trans (b.map_eq_zero_of_eq v h hij)

private def coefficientForm (T : Test n X →ₗ[ℝ] ℝ) (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ)) : V [⋀^Fin 2]→L[ℝ] ℝ :=
  let f := T.compAlternatingMap (probeForm e φ)
  ⟨⟨f.toMultilinearMap, continuous_two_form f⟩, f.map_eq_zero_of_eq'⟩

variable (A : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ) →ₗ[ℝ] 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ))
  (hA : ∀ φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ), (∀ z, 0 ≤ φ z) → ∀ z, 0 ≤ A φ z)
  (T : Test n X →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ T L)

/-- Polarization recovers the original positive directional test. -/
theorem probe_diagonal (v : V) (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ)) : probePair e v (I • v) φ = probe e v φ := by
  refine LinearMap.ext fun b ↦ ContMDiffMap.ext fun x ↦ ?_
  by_cases hx : x ∈ e.val.source
  · rw [probePair_apply e _ _ φ b hx, probe_apply e v φ b hx]
  · rw [probePair_eq_zero e _ _ φ b hx, probe_eq_zero e v φ b hx]

include hA hT in
private theorem continuous_coefficients : Continuous (fun φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ) ↦ coefficientForm e T (A φ)) := by
  have hc (v : V) : Continuous (fun φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ) ↦ T (probe e v (A φ))) :=
    continuous_test_of_positive (T.comp ((probe e v).comp A))
      (fun φ hφ ↦ hT _ (probe_pos e v (A φ) (hA φ hφ)))
  apply continuous_of_components
  intro v w
  have he (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ)) : coefficientForm e T (A φ) ![v, w] =
      (1 / 2 : ℝ) • (T (probe e v (A φ)) + T (probe e w (A φ)) -
        T (probe e (v + I • w) (A φ))) := by
    change T ((1 / 2 : ℝ) • (probe e v (A φ) + probe e w (A φ) -
      probe e (v + I • w) (A φ))) = _
    rw [map_smul, map_sub, map_add]
  simp_rw [he]
  exact ((hc v).add (hc w) |>.sub (hc (v + I • w))).const_smul (1 / 2 : ℝ)

/-- A positive functional on tests induces a positive, distributionally continuous
real (1,1) current after any positive change of scalar test function. -/
def current : LocalRegularization.PositiveCurrent
    ⟨e.val.target, e.val.open_target⟩ (imag n) where
  square v := by rw [imag_apply, imag_apply, smul_smul, I_mul_I, neg_one_smul]
  act :=
    { toFun := fun φ ↦ coefficientForm e T (A φ)
      map_add' := by
        intro φ ψ
        refine ContinuousAlternatingMap.ext fun v ↦ ?_
        change T (probePair e (v 0) (v 1) (A (φ + ψ))) = _
        rw [map_add, map_add, map_add]
        rfl
      map_smul' := by
        intro c φ
        refine ContinuousAlternatingMap.ext fun v ↦ ?_
        change T (probePair e (v 0) (v 1) (A (c • φ))) = _
        rw [map_smul, map_smul, map_smul]
        rfl
      cont := continuous_coefficients e A hA T hT }
  invariant φ v w := by
    change T (probePair e (I • v) (I • w) (A φ)) = T (probePair e v w (A φ))
    rw [probePair_I_smul]
  positive φ hφ v := by
    change 0 ≤ T (probePair e v (I • v) (A φ))
    rw [probe_diagonal]
    exact hT _ (probe_pos e v (A φ) (hA φ hφ))

theorem current_apply (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ)) (v : Fin 2 → V) :
    (current e A hA T hT).act φ v = T (probePair e (v 0) (v 1) (A φ)) := by
  rw [current]
  rfl

end KAWA.Mass
