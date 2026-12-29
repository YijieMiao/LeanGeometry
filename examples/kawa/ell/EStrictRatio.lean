module

public import EStrict
public import EHolderVolume

/-! # The strict intersection ratio under elliptic Hölder regularity

One upper semicontinuous potential represents the current and supplies the
weak limit of the smooth potentials. The full lower bound is distributional.
For each smooth approximant we obtain the corresponding trace bound. -/

public section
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

/-- Realize the strict ratio by a global potential, conditional on elliptic
regularity for positive solutions with locally half-Hölder real Hessian. -/
theorem ratio_potential_of_holder_regular (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (hreg : ∀ (q : ↥(closedForms n X)) (_ : IsKahler q) (F : FunR) (u : X → ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) →
      LocallyHolderHessian n (1/2) u →
      (∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix q j z + chartLevi u j z).PosDef ∧
        Real.log ((metricMatrix q j z + chartLevi u j z).det.re /
          (metricMatrix q j z).det.re) = F (j.val.symm z)) →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ u) :
    let M := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let t := topPowerIntegral hp α / ((n : ℝ) * M)
    0 < M ∧ 0 < t ∧ HasGlobalPotential hp α t :=
  ratio_potential hp ha hv (prescribed_of_holder_regular hp hreg)

/-- Keep the intersection ratio through global scalar smoothing and
distributional convergence of every coefficient in each preferred chart.
The smoothness implication for the elliptic equation remains a hypothesis. -/
theorem ratio_approximation_of_holder_regular (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (hreg : ∀ (q : ↥(closedForms n X)) (_ : IsKahler q) (F : FunR) (u : X → ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) →
      LocallyHolderHessian n (1/2) u →
      (∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix q j z + chartLevi u j z).PosDef ∧
        Real.log ((metricMatrix q j z + chartLevi u j z).det.re /
          (metricMatrix q j z).det.re) = F (j.val.symm z)) →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ u) :
    let M := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let t := topPowerIntegral hp α / ((n : ℝ) * M)
    0 < M ∧ 0 < t ∧ ∃ ψ : X → WithBot ℝ, RepresentsCurrent hp α t ψ ∧
      ∃ (v : ℝ → FunR)
        (T : ∀ a : X, LocalRegularization.PositiveCurrent (domain (achart V a)) (imag n)),
        (∀ s > 0, classOf n X (α + ddC n X (v s)) = classOf n X α) ∧
        (∀ s > 0, ∀ x, (n : ℝ) * t ≤ metricTrace hp (α + ddC n X (v s)) x) ∧
        (∀ s > 0, (∫ x, v s x ∂μ(hp)) = ∫ x, (ψ x).unbotD 0 ∂μ(hp)) ∧
        (∀ g : FunR, Tendsto (fun s ↦ ∫ x, g x * v s x ∂μ(hp)) (𝓝[>] 0)
          (𝓝 (∫ x, g x * (ψ x).unbotD 0 ∂μ(hp)))) ∧
        (∀ x, (T x).IsClosed) ∧
        (∀ (x : X) (φ : 𝓓(domain (achart V x), ℝ)) (a b : V),
          (T x).act φ ![a,b] = (∫ z, φ z * α.val (achart V x) z ![a,b] ∂coordHaar n) +
            ∫ y, pushTest hp (achart V x) (leviTest φ a b) y * (ψ y).unbotD 0 ∂μ(hp)) ∧
        (∀ (x : X) (φ : 𝓓(domain (achart V x), ℝ)), (∀ z, 0 ≤ φ z) → ∀ a : V,
          t * (∫ z, φ z * p.val (achart V x) z ![a, Complex.I • a] ∂coordHaar n) ≤
            (T x).act φ ![a, Complex.I • a]) ∧
        ∀ (x : X) (φ : 𝓓(domain (achart V x), ℝ)) (a b : V),
          Tendsto (fun s ↦ ∫ z, φ z * (α + ddC n X (v s)).val (achart V x) z ![a,b] ∂coordHaar n)
            (𝓝[>] 0) (𝓝 ((T x).act φ ![a,b])) := by
  obtain ⟨hM, ht, ψ, hr⟩ := ratio_potential_of_holder_regular hp ha hv hreg
  exact ⟨hM, ht, ψ, hr, strict_trace_approximation hr⟩

end KAWA.Elliptic
