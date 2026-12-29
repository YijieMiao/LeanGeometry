module

public import MAdjoint

/-!
# A scalar trace equation for the algebraic potential

Restrict the correction functional to smooth densities relative to the
reference metric. The resulting linear functional on smooth functions
satisfies a trace equation with a single finite measure when the action
is positive. No continuity or function representative of this potential
is asserted.
-/

public section
noncomputable section
namespace KAWA.Mass
open MeasureTheory DifferentialGeometry Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

/-- A smooth density acts on smooth tests by integration relative to the metric volume. -/
@[expose] def smoothDensity (hp : IsKahler p) : FunR →ₗ[ℝ] (FunR →ₗ[ℝ] ℝ) := by
  have hi (g f : FunR) : Integrable (fun x => g x * f x) μ(hp) :=
    integrable_of_continuous_riemannianVolumeMeasure (realMetric hp)
      (g.contMDiff.continuous.mul f.contMDiff.continuous)
  exact
    { toFun := fun f =>
        { toFun := fun g => ∫ x, g x * f x ∂μ(hp)
          map_add' := fun g k => by
            simp only [ContMDiffMap.coe_add, Pi.add_apply, add_mul]
            exact integral_add (hi g f) (hi k f)
          map_smul' := fun c g => by
            simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
            exact integral_const_mul c (fun x => g x * f x) }
      map_add' := fun f k => LinearMap.ext fun g => by
        change (∫ x, g x * (f x + k x) ∂μ(hp)) = _
        simp_rw [mul_add]
        exact integral_add (hi g f) (hi g k)
      map_smul' := fun c f => LinearMap.ext fun g => by
        change (∫ x, g x * (c * f x) ∂μ(hp)) = _
        simp_rw [mul_left_comm (g _) c]
        exact integral_const_mul c (fun x => g x * f x) }

theorem smoothDensity_apply (hp : IsKahler p) (f g : FunR) :
    smoothDensity hp f g = ∫ x, g x * f x ∂μ(hp) := rfl

/-- The algebraic potential obtained by restricting the correction to smooth densities. -/
@[expose] def potential (hp : IsKahler p) (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) :
    FunR →ₗ[ℝ] ℝ :=
  u.comp (smoothDensity hp)

theorem potential_apply (hp : IsKahler p) (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (f : FunR) :
    potential hp u f = u (smoothDensity hp f) := rfl

/-- Green's identity transfers the trace of the Hessian to the smooth weight. -/
theorem potential_trace_ddC (hp : IsKahler p) (α : ↥(closedForms n X))
    (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (f : FunR) :
    potential hp u (metricTrace hp (ddC n X f)) =
      action hp α u (weight (metricTrace hp) f) - pair hp (weight (metricTrace hp) f) α := by
  have he : transpose hp (weight (metricTrace hp) f) =
      smoothDensity hp (metricTrace hp (ddC n X f)) :=
    LinearMap.ext fun g => transpose_weight_trace hp f g
  rw [potential_apply, action_apply, he, add_sub_cancel_left]

/-- One finite Borel measure gives the trace equation for every smooth weight.
Its total mass agrees with that of the original form. -/
theorem potential_trace_measure (hp : IsKahler p) (α : ↥(closedForms n X))
    (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ action hp α u L) :
    ∃ ν : @Measure X (borel X), IsFiniteMeasure ν ∧ ν.real univ = pair hp (metricTrace hp) α ∧
      ∀ f : FunR, potential hp u (metricTrace hp (ddC n X f)) =
        (∫ x, f x ∂ν) - ∫ x, f x * metricTrace hp α x ∂μ(hp) := by
  obtain ⟨ν, hfin, hmass, hν⟩ := weight_measure (action hp α u) hT (trace_test hp)
  refine ⟨ν, hfin, hmass.trans (action_trace hp α u), fun f => ?_⟩
  rw [potential_trace_ddC hp α u f, hν]
  rfl

end KAWA.Mass
