module

public import MDensity
public import MRegular
public import MOverlap
public import MRepresent
public import MRatioMixed
public import MCoercive

/-! # One global scalar functional, compatible currents and regularizations -/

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
open Complex
local notation "W" => (V [⋀^Fin 2]→L[ℝ] ℝ)

/-- A joint conclusion about ordinary coordinate currents and an algebraic
functional on smooth scalar densities. The functional is not postulated
continuous or represented by a function. The family is indexed by points
of the manifold, using their preferred charts. -/
@[expose] def HasLocalRealization (hp : IsKahler p) (α : ↥(closedForms n X)) (t : ℝ) : Prop :=
  ∃ (U : FunR →ₗ[ℝ] ℝ) (ν : @Measure X (borel X))
    (T : ∀ a : X, LocalRegularization.PositiveCurrent (domain (achart V a)) (imag n)),
    IsFiniteMeasure ν ∧ ν.real univ = pair hp (metricTrace hp) α ∧
    (∀ g : FunR, U (metricTrace hp (ddC n X g)) =
      (∫ x, g x ∂ν) - ∫ x, g x * metricTrace hp α x ∂μ(hp)) ∧
    (∀ a, (T a).IsClosed) ∧
    (∀ (a : X) (φ : 𝓓(domain (achart V a), ℝ)) (v w : V),
      (T a).act φ ![v,w] = (∫ z, φ z * α.val (achart V a) z ![v,w] ∂coordHaar n) +
        U (pushTest hp (achart V a) (leviTest φ v w))) ∧
    (∀ (a : X) (φ : 𝓓(domain (achart V a), ℝ)), (∀ z, 0 ≤ φ z) → ∀ v : V,
      t * (∫ z, φ z * p.val (achart V a) z ![v, I • v] ∂coordHaar n) ≤
        (T a).act φ ![v, I • v]) ∧
    (∀ (a b : X) (φ : 𝓓(domain (achart V a), ℝ))
        (h : ∀ z ∈ tsupport φ, (achart V a).val.symm z ∈ (achart V b).val.source)
        (B : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (v w : V),
      (T a).act φ ![v,w] = ∑ i, ∑ j, (T b).act
        (changeTest hp (achart V a) (achart V b) φ h (B.coord i) (B.coord j) v w) ![B i,B j]) ∧
    ∀ (a : X) (K : Set V), IsCompact K → K ⊆ (achart V a).val.target →
      ∃ F : ℕ → V → W,
        (∀ i, ∀ z ∈ (achart V a).val.target, ContDiffAt ℝ ∞ (F i) z) ∧
        (∀ i, ∀ z ∈ (achart V a).val.target, ∀ v w, F i z ![I • v, I • w] = F i z ![v,w]) ∧
        (∀ i, ∀ z ∈ K, extDeriv (F i) z = 0) ∧
        (∀ i, ∀ z ∈ (achart V a).val.target, ∀ v,
          t * p.val (achart V a) z ![v, I • v] ≤ F i z ![v, I • v]) ∧
        ∀ φ : 𝓓(domain (achart V a), ℝ), tsupport φ ⊆ K → ∀ v : Fin 2 → V,
          Tendsto (fun i ↦ ∫ z, φ z * F i z v ∂coordHaar n) atTop (𝓝 ((T a).act φ v))

theorem realization_of_pairing (hp : IsKahler p) (α : ↥(closedForms n X))
    (t : ℝ) (ht : 0 ≤ t) (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ)
    (hu : ∀ L ∈ tests n X, t * pair hp L p ≤ pair hp L α + u (transpose hp L)) :
    HasLocalRealization hp α t := by
  have hT : ∀ L ∈ tests n X, 0 ≤ action hp α u L :=
    fun L hL ↦ le_trans (mul_nonneg ht (integral_nonneg (test_nonneg hL hp))) (hu L hL)
  obtain ⟨ν, hν, hm, he⟩ := potential_trace_measure hp α u hT
  exact ⟨potential hp u, ν, fun a ↦ chartCurrent hp (achart V a) (action hp α u) hT,
    hν, hm, he, chartCurrent_closed hp α u hT, chartCurrent_global_potential hp α u hT,
    chartCurrent_lower hp _ hT t hu,
    fun a b φ h B ↦ chartCurrent_overlap hp _ hT (achart V a) (achart V b) φ h B,
    fun a _ hK hΩ ↦ exists_chart_regularization hp α u hT t hu a hK hΩ⟩

/-- No volume or analytic existence hypothesis is required for nef classes. -/
theorem nef_realization (hp : IsKahler p) (ha : IsNef n X (classOf n X α)) :
    HasLocalRealization hp α 0 := by
  obtain ⟨u, hu⟩ := nef_pairing hp ha
  exact realization_of_pairing hp α 0 le_rfl u fun L hL ↦ by simpa only [zero_mul] using hu L hL

/-- The sharp background coefficient of Tosatti 1505.02124v3, Theorem 2.3,
conditional on the smooth prescribed volume problem. This is a test-space
statement and does not locate poles or produce a global integrable function. -/
theorem ratio_realization [Nonempty X] [NeZero n] (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (hy : ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x) :
    let M := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let t := topPowerIntegral hp α / ((n : ℝ) * M)
    0 < M ∧ 0 < t ∧ HasLocalRealization hp α t := by
  have hS : (Finset.univ.erase (0 : Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  obtain ⟨hM, ht, u, hu⟩ := mixed_ratio_pairing hp ha hv hy hS
  exact ⟨hM, ht, realization_of_pairing hp α _ ht.le u hu⟩

end KAWA.Mass
