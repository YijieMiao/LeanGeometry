module

import YRegular
import Mathlib.Util.AssertNoSorry

/-! # Caller of the global potential and simultaneous component approximation -/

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

open scoped Distributions
variable [NeZero n] [ConnectedSpace X]

example (hp : IsKahler p) (ha : IsNef n X (classOf n X α)) :
    HasGlobalPotential hp α 0 := nef_potential hp ha

example (hp : IsKahler p) (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (hy : ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x) :
    let M := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let t := topPowerIntegral hp α / ((n : ℝ) * M)
    0 < M ∧ 0 < t ∧ HasGlobalPotential hp α t := ratio_potential hp ha hv hy

example (hp : IsKahler p)
    (ν : @Measure X (borel X)) [IsFiniteMeasure ν] (a : FunR)
    (hm : ν.real univ = ∫ x, a x ∂μ(hp)) :
    ∃ (u : X → ℝ) (ψ : X → WithBot ℝ), Integrable u μ(hp) ∧ UpperSemicontinuous ψ ∧
      (∀ᵐ x ∂μ(hp), ψ x = ↑(u x)) ∧ ∀ g : FunR,
        (∫ x, u x * complexLaplacian hp g x ∂μ(hp)) =
          (∫ x, g x ∂ν) - ∫ x, g x * a x ∂μ(hp) := weak_poisson hp ν a hm

example (hp : IsKahler p)
    (ν : @Measure X (borel X)) [IsFiniteMeasure ν] (a : FunR)
    (hm : ν.real univ = ∫ x, a x ∂μ(hp))
    {u : X → ℝ} (hi : Integrable u μ(hp))
    (h : ∀ g : FunR, (∫ x, metricTrace hp (ddC n X g) x * u x ∂μ(hp)) =
      (∫ x, g x ∂ν) - ∫ x, g x * a x ∂μ(hp)) :
    ∃ v : ℝ → FunR, (∀ t > 0, (∫ x, v t x ∂μ(hp)) = ∫ x, u x ∂μ(hp)) ∧
      (∀ t > 0, ∀ x, 0 ≤ a x + metricTrace hp (ddC n X (v t)) x) ∧
      ∀ g : FunR, Tendsto (fun t ↦ ∫ x, g x * v t x ∂μ(hp)) (𝓝[>] 0)
        (𝓝 (∫ x, g x * u x ∂μ(hp))) := smooth_approximation hp ν a hm hi h

example (hp : IsKahler p) (ha : IsNef n X (classOf n X α)) :
    ∃ ψ : X → WithBot ℝ, UpperSemicontinuous ψ ∧ Integrable (fun x ↦ (ψ x).unbotD 0) μ(hp) ∧
    ∃ (v : ℝ → FunR)
      (T : ∀ a : X, LocalRegularization.PositiveCurrent (domain (achart V a)) (imag n)),
      (∀ s > 0, classOf n X (α + ddC n X (v s)) = classOf n X α) ∧
      (∀ s > 0, ∀ x, 0 ≤ metricTrace hp (α + ddC n X (v s)) x) ∧
      (∀ s > 0, (∫ x, v s x ∂μ(hp)) = ∫ x, (ψ x).unbotD 0 ∂μ(hp)) ∧
      (∀ g : FunR, Tendsto (fun s ↦ ∫ x, g x * v s x ∂μ(hp)) (𝓝[>] 0)
        (𝓝 (∫ x, g x * (ψ x).unbotD 0 ∂μ(hp)))) ∧
      (∀ x, (T x).IsClosed) ∧
      (∀ (x : X) (φ : 𝓓(domain (achart V x), ℝ)) (a b : V),
        (T x).act φ ![a,b] = (∫ z, φ z * α.val (achart V x) z ![a,b] ∂coordHaar n) +
          ∫ y, pushTest hp (achart V x) (leviTest φ a b) y * (ψ y).unbotD 0 ∂μ(hp)) ∧
      (∀ (x : X) (φ : 𝓓(domain (achart V x), ℝ)), (∀ z, 0 ≤ φ z) → ∀ a : V,
        (0:ℝ) * (∫ z, φ z * p.val (achart V x) z ![a, Complex.I • a] ∂coordHaar n) ≤
          (T x).act φ ![a, Complex.I • a]) ∧
      ∀ (x : X) (φ : 𝓓(domain (achart V x), ℝ)) (a b : V),
        Tendsto (fun s ↦ ∫ z, φ z * (α + ddC n X (v s)).val (achart V x) z ![a,b] ∂coordHaar n)
          (𝓝[>] 0) (𝓝 ((T x).act φ ![a,b])) := by
  obtain ⟨ψ,hr⟩ := nef_potential hp ha
  have h := hr.smooth_approximation
  obtain ⟨_,_,hu,_,hi,_⟩ := hr
  exact ⟨ψ,hu,hi,h⟩

example (hp : IsKahler p) {t : ℝ} {ψ : X → WithBot ℝ} (hr : RepresentsCurrent hp α t ψ)
    (hl : ∀ x, CT.LogModelAt n ψ x) :
    ∀ x, CT.UpperLeviAt p α t ψ x := hr.upper_of_log hl

assert_no_sorry weak_poisson
assert_no_sorry global_of_local
assert_no_sorry nef_potential
assert_no_sorry ratio_potential
assert_no_sorry RepresentsCurrent.smooth_approximation
assert_no_sorry RepresentsCurrent.upper_of_log

end KAWA.Yau
