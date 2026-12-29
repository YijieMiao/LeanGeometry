module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Representing positive functionals on smooth scalar tests

On a compact space every continuous test has compact support. Constants
in the smooth subspace allow positive extension by M. Riesz, followed by
the Riesz–Markov–Kakutani representation theorem.
-/

public section
noncomputable section
namespace KAWA.Mass
open MeasureTheory
open scoped Manifold ContDiff CompactlySupported

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- A positive real linear functional on smooth scalar tests on a compact
Hausdorff charted space is integration against a finite Borel measure.
No continuity hypothesis on the functional is needed. -/
theorem smooth_measure (L : FunR →ₗ[ℝ] ℝ)
    (h : ∀ g : FunR, (∀ x, 0 ≤ g x) → 0 ≤ L g) :
    ∃ μ : @Measure X (borel X), IsFiniteMeasure μ ∧ ∀ g : FunR, L g = ∫ x, g x ∂μ := by
  let i : FunR →ₗ[ℝ] C_c(X, ℝ) :=
    { toFun := fun g => ⟨⟨g, g.contMDiff.continuous⟩, HasCompactSupport.of_compactSpace _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective i := by
    intro g k hg
    exact ContMDiffMap.ext fun x => DFunLike.congr_fun hg x
  let e := LinearEquiv.ofInjective i hi
  let f : C_c(X, ℝ) →ₗ.[ℝ] ℝ := ⟨i.range, L.comp e.symm.toLinearMap⟩
  let s : PointedCone ℝ C_c(X, ℝ) :=
    { carrier := {g | ∀ x, 0 ≤ g x}
      zero_mem' := fun _ => le_rfl
      add_mem' := fun hg hk x => add_nonneg (hg x) (hk x)
      smul_mem' := fun c _ hg x => mul_nonneg c.property (hg x) }
  have hf : ∀ g : f.domain, (g : C_c(X, ℝ)) ∈ s → 0 ≤ f g := by
    intro g hg
    obtain ⟨k, rfl⟩ := e.surjective g
    change 0 ≤ L (e.symm (e k))
    rw [e.symm_apply_apply]
    exact h k hg
  have hmajor : ∀ y : C_c(X, ℝ), ∃ g : f.domain, (g : C_c(X, ℝ)) + y ∈ s := by
    intro y
    obtain ⟨b, hb⟩ := (isCompact_range y.continuous).bddBelow
    refine ⟨e (ContMDiffMap.const (-b)), fun x => ?_⟩
    change 0 ≤ -b + y x
    rw [neg_add_eq_sub, sub_nonneg]
    exact hb (Set.mem_range_self x)
  obtain ⟨G, hG, hpos⟩ := riesz_extension s f hf hmajor
  let Λ := PositiveLinearMap.mk₀ G (fun g hg => hpos g hg)
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun g => ?_⟩
  have hg : G (i g) = L (e.symm (e g)) := hG (e g)
  rw [e.symm_apply_apply] at hg
  exact hg.symm.trans (RealRMK.integral_rieszMeasure Λ (i g)).symm

end KAWA.Mass
