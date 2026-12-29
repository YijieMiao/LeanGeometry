module

public import MTest
public import MMeasure

/-!
# The action on tests and the measure of a positive test

A correction through the transpose does not change the action on tests
annihilating exact forms. For any positive action, fixing one positive
test produces one finite measure for all its smooth scalar weights.
-/

public section
noncomputable section
namespace KAWA.Mass
open MeasureTheory Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

section Action

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}

/-- The action of a form corrected by a functional on transposed tests. -/
@[expose] def action (hp : IsKahler p) (α : ↥(closedForms n X))
    (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) : Test n X →ₗ[ℝ] ℝ :=
  evalForm hp α + u.comp (transpose hp)

theorem action_apply (hp : IsKahler p) (α : ↥(closedForms n X))
    (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (L : Test n X) :
    action hp α u L = pair hp L α + u (transpose hp L) := rfl

theorem action_of_transpose_eq_zero (hp : IsKahler p) (α : ↥(closedForms n X))
    (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) {L : Test n X} (hL : transpose hp L = 0) :
    action hp α u L = pair hp L α := by
  rw [action_apply, hL, map_zero, add_zero]

/-- The total trace mass is unchanged by the correction. -/
theorem action_trace (hp : IsKahler p) (α : ↥(closedForms n X))
    (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) :
    action hp α u (metricTrace hp) = pair hp (metricTrace hp) α :=
  action_of_transpose_eq_zero hp α u (transpose_trace hp)

end Action

/-- Multiply a test by a smooth scalar function, linearly in the weight. -/
@[expose] def weight (L : Test n X) : FunR →ₗ[ℝ] Test n X where
  toFun g :=
    { toFun := fun a => g * L a
      map_add' := fun a b => by rw [map_add, mul_add]
      map_smul' := fun c a => by
        rw [map_smul]
        exact ContMDiffMap.ext fun x => mul_left_comm (g x) c (L a x) }
  map_add' g k := LinearMap.ext fun a => add_mul g k (L a)
  map_smul' c g := LinearMap.ext fun a =>
    ContMDiffMap.ext fun x => mul_assoc c (g x) (L a x)

theorem weight_apply (L : Test n X) (g : FunR) (a : ↥(closedForms n X)) :
    weight L g a = g * L a := rfl

theorem weight_one (L : Test n X) : weight L 1 = L :=
  LinearMap.ext fun a => one_mul (L a)

theorem weight_mem {L : Test n X} (hL : L ∈ tests n X) {g : FunR} (hg : ∀ x, 0 ≤ g x) :
    weight L g ∈ tests n X :=
  fun x a ha => mul_nonneg (hg x) (hL x a ha)

variable [T2Space X] [CompactSpace X]
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- A positive functional gives each positive test a finite Borel measure.
Its total mass is the value of the functional on the unweighted test. -/
theorem weight_measure (T : Test n X →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ T L)
    {L : Test n X} (hL : L ∈ tests n X) :
    ∃ μ : @Measure X (borel X), IsFiniteMeasure μ ∧ μ.real univ = T L ∧
      ∀ g : FunR, T (weight L g) = ∫ x, g x ∂μ := by
  obtain ⟨μ, hfin, hμ⟩ := smooth_measure (T.comp (weight L))
    (fun g hg => hT _ (weight_mem hL hg))
  refine ⟨μ, hfin, ?_, hμ⟩
  have h1 : T (weight L 1) = ∫ _ : X, (1 : ℝ) ∂μ := hμ 1
  rw [weight_one, integral_const, smul_eq_mul, mul_one] at h1
  exact h1.symm

end KAWA.Mass
