module

import KAWAYau

import Mathlib.Util.AssertNoSorry

/-! # At the normalized endpoint the multiplier converges to one -/

section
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

example [NeZero n] [ConnectedSpace X]
    (hp : IsKahler p) (F : FunR) (x₀ : X) (s k : ℕ → ℝ) (u : ℕ → FunR)
    (hs : ∀ i, s i ∈ Icc (0:ℝ) 1) (hk : ∀ i, 0 < k i)
    (hu : ∀ i, u i x₀ = 0) (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = k i * Real.exp (s i * F x))
    {r : ℝ} (hr : Tendsto s atTop (𝓝 r)) :
    ∃ (b δ : ℝ) (f : X → ℝ) (φ : ℕ → ℕ), 0 < b ∧ 0 < δ ∧ Tendsto k atTop (𝓝 b) ∧
      (∫ x, b * Real.exp (r * F x) ∂μ(hp)) = (∫ _ : X, (1:ℝ) ∂μ(hp)) ∧
      Continuous f ∧ StrictMono φ ∧ f x₀ = 0 ∧
      TendstoUniformly (fun i ↦ ⇑(u (φ i))) f atTop ∧
      (∀ (g : FunR) (x : X), IsLocalMax (fun y ↦ f y - g y) x →
        b * Real.exp (r * F x) ≤ relativeDet hp (p + ddC n X g) x ∧
        δ • metricMatrix p (achart V x) (chartAt V x x) ≤
          metricMatrix (p + ddC n X g) (achart V x) (chartAt V x x)) ∧
      ∀ (g : FunR) (x : X), IsLocalMin (fun y ↦ f y - g y) x →
        (metricMatrix (p + ddC n X g) (achart V x) (chartAt V x x)).PosDef →
        relativeDet hp (p + ddC n X g) x ≤ b * Real.exp (r * F x) :=
  path_test_limit hp F x₀ s k u hs hk hu hq he hr

example [NeZero n] [ConnectedSpace X]
    (hp : IsKahler p) (F : FunR) (s k : ℕ → ℝ) (u : ℕ → FunR)
    (hs : ∀ i, s i ∈ Icc (0:ℝ) 1) (hk : ∀ i, 0 < k i)
    (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = k i * Real.exp (s i * F x))
    {r : ℝ} (hr : Tendsto s atTop (𝓝 r))
    (g : FunR) (ht : TendstoUniformly (fun i ↦ ⇑(u i)) g atTop) :
    ∃ b : ℝ, 0 < b ∧ Tendsto k atTop (𝓝 b) ∧
      IsKahler (p + ddC n X g) ∧ ∀ x, relativeDet hp (p + ddC n X g) x =
        b * Real.exp (r * F x) :=
  path_smooth_limit hp F s k u hs hk hq he hr g ht

example [NeZero n] [ConnectedSpace X]
    (hp : IsKahler p) (F : FunR) (s k : ℕ → ℝ) (u : ℕ → FunR)
    (hs : ∀ i, s i ∈ Icc (0:ℝ) 1) (hk : ∀ i, 0 < k i)
    (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = k i * Real.exp (s i * F x))
    (hr : Tendsto s atTop (𝓝 1))
    (hM : (∫ x, (Real.exp (F x) - 1) ∂μ(hp)) = 0)
    (g : FunR) (ht : TendstoUniformly (fun i ↦ ⇑(u i)) g atTop) :
    Tendsto k atTop (𝓝 1) ∧ IsKahler (p + ddC n X g) ∧
      ∀ x, relativeDet hp (p + ddC n X g) x = Real.exp (F x) := by
  obtain ⟨b,_,hb,hg,h⟩ := path_smooth_limit hp F s k u hs hk hq he hr g ht
  have hm := density_mass hp ((class_eq_iff n X (p + ddC n X g) p).mpr ⟨g,rfl⟩)
  have hi := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp)
    F.contMDiff.continuous.rexp
  have hi' := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp)
    (continuous_const (y := (1 : ℝ)))
  rw [integral_sub hi hi', sub_eq_zero] at hM
  simp_rw [h, one_mul,integral_const_mul,self_density,hM] at hm
  have hv := mass_positive hp (f := fun _ ↦ 1) continuous_const (fun _ ↦ zero_lt_one)
  have hk' : b = 1 := mul_right_cancel₀ hv.ne' (hm.trans (one_mul _).symm)
  subst b
  exact ⟨hb,hg,fun x ↦ by rw [h,one_mul,one_mul]⟩

assert_no_sorry path_upper_limit
assert_no_sorry path_test_limit
assert_no_sorry path_smooth_limit
assert_no_sorry smooth_uniform_solution
assert_no_sorry uniform_upper
assert_no_sorry uniform_lower

end KAWA.Yau
