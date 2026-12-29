module

public import MLift

/-! # A weak scalar trace solution determines each smooth chart coefficient -/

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

private theorem support_line {Ω : TopologicalSpace.Opens V} (φ : 𝓓(Ω, ℝ)) (v : V) :
    tsupport (TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hn
  apply hz
  rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le _ le_top,
    fderiv_of_notMem_tsupport ℝ hn]
  rfl

theorem leviTest_support {Ω : TopologicalSpace.Opens V} (φ : 𝓓(Ω, ℝ)) (v w : V) :
    tsupport (leviTest φ v w) ⊆ tsupport φ := by
  have ht (v w : V) : tsupport (twice φ v w) ⊆ tsupport φ :=
    (support_line _ w).trans (support_line φ v)
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hn
  apply hz
  change 1 / (2:ℝ) * (twice φ (Complex.I • v) w z - twice φ v (Complex.I • w) z) = 0
  rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hn (ht (Complex.I • v) w h)),
    image_eq_zero_of_notMem_tsupport (fun h ↦ hn (ht v (Complex.I • w) h)), sub_zero, mul_zero]

theorem smooth_levi_integral (hp : IsKahler p) (a : X)
    (φ : 𝓓(domain (achart V a), ℝ)) (v w : V) (g : FunR) :
    (∫ x, pushTest hp (achart V a) (leviTest φ v w) x * g x ∂μ(hp)) =
      ∫ z, φ z * (ddC n X g).val (achart V a) z ![v,w] ∂coordHaar n := by
  simp_rw [mul_comm _ (g _)]
  rw [← smoothDensity_apply, pushTest_density, ← transpose_probe, ← pair_probePair hp a]
  rfl

/-- A test supported where a trace solution agrees with a smooth function
sees precisely the smooth Hessian there, including the mixed components. -/
theorem levi_of_smooth_contact [ConnectedSpace X] [NeZero n] (hp : IsKahler p)
    (U : FunR →ₗ[ℝ] ℝ) {ψ : X → ℝ} (hψ : Integrable ψ μ(hp))
    (h : ∀ k : FunR, U (metricTrace hp (ddC n X k)) =
      ∫ x, metricTrace hp (ddC n X k) x * ψ x ∂μ(hp))
    (a : X) (φ : 𝓓(domain (achart V a), ℝ)) (v w : V) (g : FunR)
    (hg : ∀ z ∈ tsupport φ, ψ ((achart V a).val.symm z) = g ((achart V a).val.symm z)) :
    U (pushTest hp (achart V a) (leviTest φ v w)) =
      ∫ z, φ z * (ddC n X g).val (achart V a) z ![v,w] ∂coordHaar n := by
  rw [levi_pairing_of_trace hp U hψ h, ← smooth_levi_integral hp]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  let e := achart V a
  change pushTest hp e (leviTest φ v w) x * ψ x = pushTest hp e (leviTest φ v w) x * g x
  by_cases hx : x ∈ e.val.source
  · by_cases hz : e.val x ∈ tsupport φ
    · have hgx : ψ x = g x := by
        have he : ψ (e.val.symm (e.val x)) = g (e.val.symm (e.val x)) := hg _ hz
        rwa [e.val.left_inv hx] at he
      simp only [hgx]
    · have ht : e.val x ∉ tsupport (leviTest φ v w) := fun hu ↦ hz (leviTest_support φ v w hu)
      rw [pushTest_apply hp e _ hx, normalize_apply, image_eq_zero_of_notMem_tsupport ht,
        zero_mul, zero_mul, zero_mul]
  · rw [pushTest_zero hp e _ hx, zero_mul, zero_mul]

end KAWA.Mass
