module

public import YBalance

/-! # Recovering weak convergence of potentials from their traces -/

public section
noncomputable section
namespace KAWA.Yau
open KAWA.Mass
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

variable [NeZero n] [ConnectedSpace X]

/-- Fix the additive constant *after* solving, so the same real mass can
be used for all approximations. -/
theorem solve_with_mass (hp : IsKahler p) (f : FunR)
    (h : (∫ x, f x ∂μ(hp)) = 0) (b : ℝ) :
    ∃ u : FunR, (∫ x, u x ∂μ(hp)) = b ∧ ∀ x, metricTrace hp (ddC n X u) x = f x := by
  let : IsFiniteMeasure μ(hp) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  obtain ⟨u,hu⟩ := smooth_centered hp f h
  have hv := mass_positive hp (f := fun _ ↦ 1) continuous_const (fun _ ↦ zero_lt_one)
  rw [integral_const, smul_eq_mul, mul_one] at hv
  let c := (b - ∫ x, u x ∂μ(hp)) / μ(hp).real univ
  let k : FunR := ⟨fun _ ↦ c, contMDiff_const⟩
  have hz : ddC n X k = 0 := ddC_zero_of_locally_constant k fun _ ↦ Eventually.of_forall fun _ ↦ rfl
  refine ⟨u+k, ?_,by rw [map_add,hz,add_zero]; exact hu⟩
  have hi := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp)
    u.contMDiff.continuous
  change (∫ x, u x + c ∂μ(hp)) = b
  rw [integral_add hi (integrable_const _), integral_const, smul_eq_mul, mul_comm,
    show c * μ(hp).real univ = b - ∫ x, u x ∂μ(hp) from div_mul_cancel₀ _ hv.ne',
    add_sub_cancel]

/-- Constant mode plus scalar Laplacian modes exhaust the smooth test space. -/
theorem test_decomposition (hp : IsKahler p) (f : FunR) :
    ∃ (g : FunR) (c : ℝ), ∀ u : X → ℝ, Integrable u μ(hp) →
      (∫ x, f x * u x ∂μ(hp)) =
        (∫ x, metricTrace hp (ddC n X g) x * u x ∂μ(hp)) + c * ∫ x, u x ∂μ(hp) := by
  obtain ⟨⟨g,c⟩,⟨_,hg⟩,_⟩ := normalized_trace_unique hp f
  refine ⟨g,c,?_⟩
  intro u hu
  rw [← integral_const_mul, ← integral_add (integrable_smooth_mul hp hu _) (hu.const_mul c)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← add_mul]
  exact congrArg (· * u x) (hg x).symm

/-- The normalization is imposed at the level of functions, without
invoking a separate distributional uniqueness theorem. -/
theorem weak_convergence {ι : Type*} {l : Filter ι} (hp : IsKahler p)
    {u : X → ℝ} (hi : Integrable u μ(hp)) (v : ι → FunR)
    (hm : ∀ᶠ i in l, (∫ x, v i x ∂μ(hp)) = ∫ x, u x ∂μ(hp))
    (ht : ∀ g : FunR, Tendsto (fun i ↦ ∫ x, g x * metricTrace hp (ddC n X (v i)) x ∂μ(hp)) l
      (𝓝 (∫ x, metricTrace hp (ddC n X g) x * u x ∂μ(hp)))) :
    ∀ f : FunR, Tendsto (fun i ↦ ∫ x, f x * v i x ∂μ(hp)) l
      (𝓝 (∫ x, f x * u x ∂μ(hp))) := by
  intro f
  obtain ⟨g,c,he⟩ := test_decomposition hp f
  rw [he u hi]
  apply ((ht g).add_const _).congr'
  filter_upwards [hm] with i h
  have hv := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp)
    (v i).contMDiff.continuous
  rw [he _ hv, h, integral_mul_trace_ddC_comm hp g (v i)]
  exact congrArg (· + c * ∫ x, u x ∂μ(hp))
    (integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _))

end KAWA.Yau
