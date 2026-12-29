module

public import MTwice
public import MClosed
public import Mathlib.Tactic.Ring

/-! # The algebraic local potential and its tested complex Hessian -/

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

omit [T2Space X] [CompactSpace X] in
private theorem smooth_integrable (e : Chart n X) (φ : 𝓓(domain e, ℝ)) (g : FunR) :
    Integrable (fun z ↦ φ z * g (e.val.symm z)) (coordHaar n) :=
  integrable_test_mul (coordHaar n) φ (g ∘ e.val.symm)
    fun _ hz ↦ (smooth_in_chart g e hz).continuousAt

/-- Testing a smooth scalar function against a chart density. -/
@[expose] def localDensity (e : Chart n X) :
    𝓓(domain e, ℝ) →ₗ[ℝ] (FunR →ₗ[ℝ] ℝ) where
  toFun φ := {
    toFun := fun g ↦ ∫ z, φ z * g (e.val.symm z) ∂coordHaar n
    map_add' := by
      intro f g
      change (∫ z, φ z * (f (e.val.symm z) + g (e.val.symm z)) ∂coordHaar n) = _
      simp_rw [mul_add]
      exact integral_add (smooth_integrable e φ f) (smooth_integrable e φ g)
    map_smul' := by
      intro r g
      change (∫ z, φ z * (r * g (e.val.symm z)) ∂coordHaar n) = _
      simp_rw [mul_left_comm (φ _) r, integral_const_mul]
      rfl }
  map_add' := by
    intro φ ψ
    refine LinearMap.ext fun g ↦ ?_
    change (∫ z, (φ z + ψ z) * g (e.val.symm z) ∂coordHaar n) = _
    simp_rw [add_mul]
    exact integral_add (smooth_integrable e φ g) (smooth_integrable e ψ g)
  map_smul' := by
    intro r φ
    refine LinearMap.ext fun g ↦ ?_
    change (∫ z, (r * φ z) * g (e.val.symm z) ∂coordHaar n) = _
    simp_rw [mul_assoc, integral_const_mul]
    rfl

/-- The tested local scalar functional, with no continuity assertion. -/
@[expose] def localPotential (e : Chart n X) (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) :
    𝓓(domain e, ℝ) →ₗ[ℝ] ℝ := u.comp (localDensity e)

/-- Adjoint scalar test for the normalized real Levi form on a pair. -/
@[expose] def leviTest {Ω : TopologicalSpace.Opens V} (φ : 𝓓(Ω, ℝ)) (v w : V) : 𝓓(Ω, ℝ) :=
  (1 / 2 : ℝ) • (twice φ (Complex.I • v) w - twice φ v (Complex.I • w))

theorem transpose_probe (hp : IsKahler p) (a : X) (φ : 𝓓(domain (achart V a), ℝ)) (v w : V) :
    transpose hp (probePair (achart V a) v w (normalize hp (achart V a) φ)) =
      localDensity (achart V a) (leviTest φ v w) := by
  let e := achart V a
  refine LinearMap.ext fun g ↦ ?_
  change pair hp (probePair (achart V a) v w (normalize hp (achart V a) φ)) (ddC n X g) = _
  rw [pair_probePair, leviTest, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
  let f : V → ℝ := g ∘ e.val.symm
  have hf : ∀ z ∈ domain e, ContDiffAt ℝ ∞ f z := fun z hz ↦ smooth_in_chart g e hz
  let H (v w : V) (z : V) := fderiv ℝ (fderiv ℝ f) z v w
  have hi (v w : V) : Integrable (fun z ↦ φ z * H v w z) (coordHaar n) :=
    integrable_test_mul _ φ _ fun z hz ↦
      ((((hf z hz).fderiv_right (m := ∞) (by simp)).continuousAt_fderiv (by simp)).clm_apply
        continuousAt_const).clm_apply continuousAt_const
  have he (v w : V) : localDensity (achart V a) (twice φ v w) g =
      ∫ z, φ z * H v w z ∂coordHaar n := (integrate_twice _ φ f hf v w).symm
  rw [he, he, ← integral_sub (hi _ _) (hi _ _), ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z ↦ ?_
  by_cases hz : z ∈ e.val.target
  · have hg : ContDiffAt ℝ 2 (g ∘ e.val.symm) z := (hf z hz).of_le (by simp)
    change φ z * (ddC n X g).val e z ![v,w] =
      1 / 2 * (φ z * H (Complex.I • v) w z - φ z * H v (Complex.I • w) z)
    rw [ddC_apply g e hz, extDeriv_dC_eq hg]
    simp only [leviValue, H, f]
    ring
  · simp only [image_eq_zero_of_notMem_tsupport (fun hu ↦ hz (φ.tsupport_subset hu)),
      zero_mul, sub_zero, mul_zero]

/-- Every tested coefficient of the closed current is the smooth coefficient
plus the algebraic complex Hessian of the same local scalar functional. -/
theorem chartCurrent_potential (hp : IsKahler p) (α : ↥(closedForms n X))
    (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ action hp α u L)
    (a : X) (φ : 𝓓(domain (achart V a), ℝ)) (v w : V) :
    (chartCurrent hp (achart V a) (action hp α u) hT).act φ ![v,w] =
      (∫ z, φ z * α.val (achart V a) z ![v,w] ∂coordHaar n) +
        localPotential (achart V a) u (leviTest φ v w) := by
  rw [chartCurrent_apply, action_apply, pair_probePair, transpose_probe]
  rfl

end KAWA.Mass
