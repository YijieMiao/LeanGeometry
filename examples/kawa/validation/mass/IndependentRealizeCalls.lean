module

import KAWAMass

import Mathlib.Util.AssertNoSorry

/-! Joint application with the conclusion expanded, plus the Poisson reduction. -/
noncomputable section
namespace IndependentMassRealizeCalls
open KAWA KAWA.Mass MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Distributions Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p a : ↥(closedForms n X)}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "V" => (Fin n → ℂ)
local notation "SmoothR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
local notation "vol₀" h => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

-- No prescribed-volume solver is needed at coefficient zero.
example (hp : IsKahler p) (ha : IsNef n X (classOf n X a)) :
    HasLocalRealization hp a 0 :=
  nef_realization hp ha

-- Check every field simultaneously, including overlap and compact-set limits.
example [Nonempty X] [NeZero n] (hp : IsKahler p) (ha : IsNef n X (classOf n X a))
    (hv : 0 < topPowerIntegral hp a)
    (solve : ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : SmoothR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ), IsKahler q ∧
        classOf n X q = classOf n X b ∧ 0 < k ∧ ∀ x, relativeDet hp q x = k * ρ x) :
    let m := mixedPowerIntegral hp a (Finset.univ.erase (0 : Fin n))
    let c := topPowerIntegral hp a / ((n : ℝ) * m)
    0 < m ∧ 0 < c ∧
    ∃ (U : SmoothR →ₗ[ℝ] ℝ) (ν : Measure X)
      (T : ∀ x : X, LocalRegularization.PositiveCurrent (domain (achart V x)) (imag n)),
      IsFiniteMeasure ν ∧ ν.real univ = pair hp (metricTrace hp) a ∧
      (∀ g : SmoothR, U (metricTrace hp (ddC n X g)) =
        (∫ y, g y ∂ν) - ∫ y, g y * metricTrace hp a y ∂(vol₀ hp)) ∧
      (∀ x : X, (T x).IsClosed) ∧
      (∀ (x : X) (φ : 𝓓(domain (achart V x), ℝ)) (v w : V),
        (T x).act φ ![v,w] =
          (∫ z, φ z * a.val (achart V x) z ![v,w] ∂coordHaar n) +
            U (pushTest hp (achart V x) (leviTest φ v w))) ∧
      (∀ (x : X) (φ : 𝓓(domain (achart V x), ℝ)), (∀ z, 0 ≤ φ z) → ∀ v : V,
        c * (∫ z, φ z * p.val (achart V x) z ![v, Complex.I • v] ∂coordHaar n) ≤
          (T x).act φ ![v, Complex.I • v]) ∧
      (∀ (x y : X) (φ : 𝓓(domain (achart V x), ℝ))
        (h : ∀ z ∈ tsupport φ, (achart V x).val.symm z ∈ (achart V y).val.source)
        (B : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (v w : V),
        (T x).act φ ![v,w] = ∑ i, ∑ j, (T y).act
          (changeTest hp (achart V x) (achart V y) φ h (B.coord i) (B.coord j) v w) ![B i,B j]) ∧
      ∀ (x : X) (K : Set V), IsCompact K → K ⊆ (achart V x).val.target →
        ∃ F : ℕ → V → (V [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ i, ∀ z ∈ (achart V x).val.target, ContDiffAt ℝ ∞ (F i) z) ∧
          (∀ i, ∀ z ∈ (achart V x).val.target, ∀ v w,
            F i z ![Complex.I • v, Complex.I • w] = F i z ![v,w]) ∧
          (∀ i, ∀ z ∈ K, extDeriv (F i) z = 0) ∧
          (∀ i, ∀ z ∈ (achart V x).val.target, ∀ v,
            c * p.val (achart V x) z ![v, Complex.I • v] ≤ F i z ![v, Complex.I • v]) ∧
          ∀ φ : 𝓓(domain (achart V x), ℝ), tsupport φ ⊆ K → ∀ v : Fin 2 → V,
            Tendsto (fun i => ∫ z, φ z * F i z v ∂coordHaar n) atTop (𝓝 ((T x).act φ v)) :=
  ratio_realization hp ha hv solve

example [ConnectedSpace X] [NeZero n] (hp : IsKahler p) (f : SmoothR) :
    ∃ (g : SmoothR) (c : ℝ), f = metricTrace hp (ddC n X g) + c • (1 : SmoothR) :=
  exists_trace_ddC_add_const hp f

-- Integrability and the independent weak trace solution are explicit.
example [ConnectedSpace X] [NeZero n] (hp : IsKahler p) (U : SmoothR →ₗ[ℝ] ℝ) :
    (∃ ψ : X → ℝ, Integrable ψ (vol₀ hp) ∧
      ∀ g : SmoothR, U g = ∫ x, g x * ψ x ∂(vol₀ hp)) ↔
    ∃ ψ : X → ℝ, Integrable ψ (vol₀ hp) ∧ ∀ g : SmoothR,
      U (metricTrace hp (ddC n X g)) =
        ∫ x, metricTrace hp (ddC n X g) x * ψ x ∂(vol₀ hp) :=
  representable_iff_trace hp U

example [ConnectedSpace X] [NeZero n] (hp : IsKahler p)
    (U : SmoothR →ₗ[ℝ] ℝ) (ψ : X → ℝ) (hψ : Integrable ψ (vol₀ hp))
    (h : ∀ g : SmoothR, U (metricTrace hp (ddC n X g)) =
      ∫ x, metricTrace hp (ddC n X g) x * ψ x ∂(vol₀ hp))
    (x : X) (φ : 𝓓(domain (achart V x), ℝ)) (v w : V) :
    U (pushTest hp (achart V x) (leviTest φ v w)) =
      ∫ y, pushTest hp (achart V x) (leviTest φ v w) y * ψ y ∂(vol₀ hp) :=
  levi_pairing_of_trace hp U hψ h x φ v w

assert_no_sorry KAWA.Mass.nef_realization
assert_no_sorry KAWA.Mass.ratio_realization
assert_no_sorry KAWA.Mass.exists_trace_ddC_add_const
assert_no_sorry KAWA.Mass.eq_add_integral_of_trace_ddC_eq
assert_no_sorry KAWA.Mass.representable_iff_trace
assert_no_sorry KAWA.Mass.pushTest_levi_integral
assert_no_sorry KAWA.Mass.levi_pairing_of_trace

end IndependentMassRealizeCalls
