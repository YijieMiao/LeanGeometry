module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # Using a single potential and a prescribed lower bound on the trace -/

section
noncomputable section
namespace KAWA.Elliptic
open KAWA.Yau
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
variable (hp : IsKahler p) (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (hreg : ∀ (b : ↥(closedForms n X)) (_ : IsKahler b)
      (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯) (v : X → ℝ),
      (∀ e : Chart n X, ∀ z ∈ e.val.target, ContDiffAt ℝ 2 (v ∘ e.val.symm) z) →
      LocallyHolderHessian n (1 / 2) v →
      (∀ e : Chart n X, ∀ z ∈ e.val.target,
        (metricMatrix b e z + chartLevi v e z).PosDef ∧
        Real.log ((metricMatrix b e z + chartLevi v e z).det.re /
          (metricMatrix b e z).det.re) = f (e.val.symm z)) →
      ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ v)

include ha hv hreg

example :
    let m := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let c := topPowerIntegral hp α / ((n : ℝ) * m)
    0 < m ∧ 0 < c ∧ HasGlobalPotential hp α c :=
  ratio_potential_of_holder_regular hp ha hv hreg

example :
    let m := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let c := topPowerIntegral hp α / ((n : ℝ) * m)
    0 < m ∧ 0 < c ∧ ∃ ψ : X → WithBot ℝ, RepresentsCurrent hp α c ψ ∧
      ∃ (u : ℝ → FunR)
        (R : ∀ a : X, LocalRegularization.PositiveCurrent (domain (achart V a)) (imag n)),
        (∀ s > 0, classOf n X (α + ddC n X (u s)) = classOf n X α) ∧
        (∀ s > 0, ∀ x, (n : ℝ) * c ≤ metricTrace hp (α + ddC n X (u s)) x) ∧
        (∀ s > 0, (∫ x, u s x ∂μ(hp)) = ∫ x, (ψ x).unbotD 0 ∂μ(hp)) ∧
        (∀ g : FunR, Tendsto (fun s ↦ ∫ x, g x * u s x ∂μ(hp)) (𝓝[>] 0)
          (𝓝 (∫ x, g x * (ψ x).unbotD 0 ∂μ(hp)))) ∧
        (∀ a, (R a).IsClosed) ∧
        (∀ (a : X) (η : 𝓓(domain (achart V a), ℝ)) (v w : V),
          (R a).act η ![v,w] = (∫ z, η z * α.val (achart V a) z ![v,w] ∂coordHaar n) +
            ∫ x, pushTest hp (achart V a) (leviTest η v w) x * (ψ x).unbotD 0 ∂μ(hp)) ∧
        (∀ (a : X) (η : 𝓓(domain (achart V a), ℝ)), (∀ z, 0 ≤ η z) → ∀ v : V,
          c * (∫ z, η z * p.val (achart V a) z ![v, Complex.I • v] ∂coordHaar n) ≤
            (R a).act η ![v, Complex.I • v]) ∧
        ∀ (a : X) (η : 𝓓(domain (achart V a), ℝ)) (v w : V),
          Tendsto (fun s ↦ ∫ z, η z * (α + ddC n X (u s)).val (achart V a) z ![v,w] ∂coordHaar n)
            (𝓝[>] 0) (𝓝 ((R a).act η ![v,w])) :=
  ratio_approximation_of_holder_regular hp ha hv hreg

-- The exact trace coefficient is the ratio of the two intersection numbers.
example :
    let m := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    ∃ ψ : X → WithBot ℝ, RepresentsCurrent hp α (topPowerIntegral hp α / ((n : ℝ) * m)) ψ ∧
      ∃ u : ℝ → FunR, (∀ s > 0, ∀ x,
        topPowerIntegral hp α / m ≤ metricTrace hp (α + ddC n X (u s)) x) ∧
        ∀ g : FunR, Tendsto (fun s ↦ ∫ x, g x * u s x ∂μ(hp)) (𝓝[>] 0)
          (𝓝 (∫ x, g x * (ψ x).unbotD 0 ∂μ(hp))) := by
  obtain ⟨hm,_,ψ,hr,u,_,_,ht,_,hw,_⟩ := ratio_approximation_of_holder_regular hp ha hv hreg
  refine ⟨ψ,hr,u,fun s hs x ↦ ?_,hw⟩
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  exact (show topPowerIntegral hp α / mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n)) =
    (n : ℝ) * (topPowerIntegral hp α / ((n : ℝ) *
      mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n)))) by field_simp).trans_le (ht s hs x)

assert_no_sorry KAWA.Elliptic.ratio_potential_of_holder_regular
assert_no_sorry KAWA.Elliptic.ratio_approximation_of_holder_regular
#print axioms KAWA.Elliptic.ratio_potential_of_holder_regular
#print axioms KAWA.Elliptic.ratio_approximation_of_holder_regular

end KAWA.Elliptic
