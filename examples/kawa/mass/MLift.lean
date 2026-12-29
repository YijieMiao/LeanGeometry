module

public import MRealize
public import MScalarRigidity

/-! # Recover the full scalar functional from a weak trace solution -/

public section
noncomputable section
namespace KAWA.Mass
open MeasureTheory DifferentialGeometry Filter Set Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

open scoped Distributions

theorem integrable_smooth_mul (hp : IsKahler p) {ψ : X → ℝ}
    (hψ : Integrable ψ μ(hp)) (g : FunR) : Integrable (fun x ↦ g x * ψ x) μ(hp) := by
  obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn g.contMDiff.continuous.continuousOn
  exact hψ.bdd_mul g.contMDiff.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ hc x (mem_univ _))

/-- An integrable representative defines an algebraic functional on smooth tests. -/
@[expose] def ofFunction (hp : IsKahler p) {ψ : X → ℝ}
    (hψ : Integrable ψ μ(hp)) : FunR →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x * ψ x ∂μ(hp)
  map_add' := by
    intro g k
    simp only [ContMDiffMap.coe_add, Pi.add_apply, add_mul]
    exact integral_add (integrable_smooth_mul hp hψ g) (integrable_smooth_mul hp hψ k)
  map_smul' := by
    intro c g
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul c (fun x ↦ g x * ψ x)

/-- On a connected manifold, finding an integrable representative requires
only the scalar trace equation. No equation for mixed derivatives of the
representative is assumed. -/
theorem representable_iff_trace [ConnectedSpace X] [NeZero n] (hp : IsKahler p)
    (U : FunR →ₗ[ℝ] ℝ) :
    (∃ ψ : X → ℝ, Integrable ψ μ(hp) ∧ ∀ g : FunR, U g = ∫ x, g x * ψ x ∂μ(hp)) ↔
    ∃ ψ : X → ℝ, Integrable ψ μ(hp) ∧ ∀ g : FunR, U (metricTrace hp (ddC n X g)) =
      ∫ x, metricTrace hp (ddC n X g) x * ψ x ∂μ(hp) := by
  constructor
  · rintro ⟨ψ, hψ, hu⟩
    exact ⟨ψ, hψ, fun g ↦ hu _⟩
  rintro ⟨ψ, hψ, hu⟩
  obtain ⟨C, hC⟩ := eq_add_integral_of_trace_ddC_eq hp U (ofFunction hp hψ) hu
  let : IsFiniteMeasure μ(hp) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  refine ⟨fun x ↦ ψ x + C, hψ.add (integrable_const C), fun g ↦ ?_⟩
  have hi := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp) g.contMDiff.continuous
  rw [hC]
  simp_rw [mul_add, mul_comm (g _) C]
  rw [integral_add (integrable_smooth_mul hp hψ g) (hi.const_mul C), integral_const_mul]
  rfl

/-- The normalized coordinate Levi tests have integral zero, so they do not
depend on the choice of additive constant in the trace equation. -/
theorem pushTest_levi_integral (hp : IsKahler p) (a : X)
    (φ : 𝓓(domain (achart V a), ℝ)) (v w : V) :
    (∫ x, pushTest hp (achart V a) (leviTest φ v w) x ∂μ(hp)) = 0 := by
  let e := achart V a
  have h := congrArg (fun l : FunR →ₗ[ℝ] ℝ ↦ l 1) (transpose_probe hp a φ v w).symm
  rw [← pushTest_density hp, smoothDensity_apply] at h
  have he : (ddC n X (1 : FunR)) = 0 := by
    refine Subtype.ext ?_
    funext f z
    change (ddC n X (1 : FunR)).val f z = 0
    by_cases hz : z ∈ f.val.target
    · rw [ddC_apply _ f hz]
      change extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ (fun _ : V ↦ (1:ℝ)) y)) z = 0
      simp [extDeriv]
      ext y
      simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    · exact (ddC n X (1 : FunR)).property.1 f z hz
  change (∫ x, (1:ℝ) * pushTest hp e (leviTest φ v w) x ∂μ(hp)) =
    pair hp (probePair e v w (normalize hp e φ)) (ddC n X (1 : FunR)) at h
  simpa only [one_mul, he, map_zero] using h

theorem levi_pairing_of_trace [ConnectedSpace X] [NeZero n] (hp : IsKahler p)
    (U : FunR →ₗ[ℝ] ℝ) {ψ : X → ℝ} (hψ : Integrable ψ μ(hp))
    (h : ∀ g : FunR, U (metricTrace hp (ddC n X g)) =
      ∫ x, metricTrace hp (ddC n X g) x * ψ x ∂μ(hp))
    (a : X) (φ : 𝓓(domain (achart V a), ℝ)) (v w : V) :
    U (pushTest hp (achart V a) (leviTest φ v w)) =
      ∫ x, pushTest hp (achart V a) (leviTest φ v w) x * ψ x ∂μ(hp) := by
  obtain ⟨C, hC⟩ := eq_add_integral_of_trace_ddC_eq hp U (ofFunction hp hψ) h
  rw [hC, pushTest_levi_integral, mul_zero, add_zero]
  rfl

end KAWA.Mass
