module

public import ERegularity
public import EStrictRatio

/-! # Smooth prescribed volume and the strict current for a nef class

On a compact connected Kähler manifold of positive dimension, the elliptic
regularity argument closes the continuity path for the smooth volume
equation. In the mass construction this supplies a global potential at
the ratio of intersection numbers. Global smoothing preserves the trace
inequality. The lower bound on the full form holds for the limit current. -/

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

/-- Prescribe a smooth positive density up to scale in any Kähler class.
The reference volume may come from a different Kähler class. -/
theorem prescribed_volume (hp : IsKahler p) :
    ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x :=
  prescribed_of_holder_regular hp kahler_regular

/-- The smooth complex Monge–Ampère equation for data of compatible
total mass has a unique solution normalized to have supremum zero. -/
theorem normalized_volume (hp : IsKahler p) :
    ∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (F : FunR),
      (∫ x, (Real.exp (F x) - 1) ∂μ(hb)) = 0 →
      ∃! u : FunR, sSup (Set.range ⇑u) = 0 ∧ IsKahler (b + ddC n X u) ∧
        ∀ x, relativeDet hb (b + ddC n X u) x = Real.exp (F x) :=
  normalized_of_holder_regular hp kahler_regular

/-- A nef class of positive top self-intersection admits compatible
local realizations with the strict intersection ratio as coefficient. -/
theorem ratio_realization (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α) :
    let M := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let t := topPowerIntegral hp α / ((n : ℝ) * M)
    0 < M ∧ 0 < t ∧ HasLocalRealization hp α t :=
  ratio_realization_of_holder_regular hp ha hv kahler_regular

/-- One global upper semicontinuous integrable potential realizes the
same strict lower bound in all preferred charts. -/
theorem ratio_potential (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α) :
    let M := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let t := topPowerIntegral hp α / ((n : ℝ) * M)
    0 < M ∧ 0 < t ∧ HasGlobalPotential hp α t :=
  ratio_potential_of_holder_regular hp ha hv kahler_regular

/-- A common family of smooth global potentials converges weakly to the
strict current in each preferred chart. The cohomology class and mean
are fixed. The trace lower bound is uniform in positive smoothing time. -/
theorem ratio_approximation (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α) :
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
            (𝓝[>] 0) (𝓝 ((T x).act φ ![a,b])) :=
  ratio_approximation_of_holder_regular hp ha hv kahler_regular

end KAWA.Elliptic
