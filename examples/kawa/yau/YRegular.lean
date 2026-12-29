module

public import YDistribution
public import YGlobal
public import YApprox

/-! # Global smooth approximation in the same class with a nonnegative trace -/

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

open scoped Distributions

/-- Every integrable solution can be approximated with its exact mean.
The same smooth functions obey a pointwise lower bound on their Laplacian. -/
theorem smooth_approximation [NeZero n] [ConnectedSpace X] (hp : IsKahler p)
    (ν : @Measure X (borel X)) [IsFiniteMeasure ν] (a : FunR)
    (hm : ν.real univ = ∫ x, a x ∂μ(hp))
    {u : X → ℝ} (hi : Integrable u μ(hp))
    (h : ∀ g : FunR, (∫ x, metricTrace hp (ddC n X g) x * u x ∂μ(hp)) =
      (∫ x, g x ∂ν) - ∫ x, g x * a x ∂μ(hp)) :
    ∃ v : ℝ → FunR, (∀ t > 0, (∫ x, v t x ∂μ(hp)) = ∫ x, u x ∂μ(hp)) ∧
      (∀ t > 0, ∀ x, 0 ≤ a x + metricTrace hp (ddC n X (v t)) x) ∧
      ∀ g : FunR, Tendsto (fun t ↦ ∫ x, g x * v t x ∂μ(hp)) (𝓝[>] 0)
        (𝓝 (∫ x, g x * u x ∂μ(hp))) := by
  obtain ⟨ρ,hr,hw⟩ := heat_approximation hp ν
  exact approximate_from_densities hp ν a hm hi h ρ hr hw

/-- Every chart and all pairs of real vectors use the same global smooth
approximants. Positivity of the full matrix is asserted only for the limit.
The nonnegative trace bound holds for every positive smoothing time. -/
theorem RepresentsCurrent.smooth_approximation [NeZero n] [ConnectedSpace X]
    {hp : IsKahler p} {t : ℝ} {ψ : X → WithBot ℝ} (hr : RepresentsCurrent hp α t ψ) :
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
        t * (∫ z, φ z * p.val (achart V x) z ![a, Complex.I • a] ∂coordHaar n) ≤
          (T x).act φ ![a, Complex.I • a]) ∧
      ∀ (x : X) (φ : 𝓓(domain (achart V x), ℝ)) (a b : V),
        Tendsto (fun s ↦ ∫ z, φ z * (α + ddC n X (v s)).val (achart V x) z ![a,b] ∂coordHaar n)
          (𝓝[>] 0) (𝓝 ((T x).act φ ![a,b])) := by
  obtain ⟨ν,T,_,_,hi,hν,hm,he,_,hclosed,hcoef,hl,_⟩ := hr
  obtain ⟨v,hv,ht,hw⟩ := KAWA.Yau.smooth_approximation hp ν (metricTrace hp α) hm hi he
  refine ⟨v,T,fun s _ ↦ (class_eq_iff n X _ _).mpr ⟨v s,rfl⟩,?_,hv,hw,
    hclosed,hcoef,hl,?_⟩
  · intro s hs x
    rw [map_add]
    exact ht s hs x
  intro x φ a b
  rw [hcoef]
  exact mixed_convergence hp α _ v hw x φ a b

end KAWA.Yau
