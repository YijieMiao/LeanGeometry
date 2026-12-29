module

public import MetricSeed
import Mathlib.Util.AssertNoSorry

/-!
# Independent tests of the smooth metric system

The last client uses the closed-interval derivative at every included
time, including both endpoints, and the squared-cutoff identity.
-/

public section
noncomputable section
namespace KAWA.OpenDomain.MetricSeedTests
open Matrix Complex Set Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder NNReal ENNReal
open DifferentialGeometry.Analysis.Parabolic.Euclidean

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => Matrix ι ι ℝ
local notation "D" => SourceLinearMap EU Mat

example (L : EU ≃L[ℝ] V) : Mat → M := seedPrincipal L

example (L : EU ≃L[ℝ] V) (A : Mat) : seedPrincipal L A⁻¹ = complexHeatMatrix L A :=
  seedPrincipal_apply L A

example (L : EU ≃L[ℝ] V) : ContDiff ℝ ∞ (seedPrincipal L) := contDiff_seedPrincipal L

example (L : EU ≃L[ℝ] V) : Mat × Mat × D → Mat := seedForcing L

example (L : EU ≃L[ℝ] V) (A : Mat) (W : D) :
    seedForcing L (A⁻¹,A,W) = metricHeatSource A (W.comp L.symm.toContinuousLinearMap) :=
  seedForcing_apply L A W

example (L : EU ≃L[ℝ] V) : ContDiff ℝ ∞ (seedForcing L) := contDiff_seedForcing L

example : Mat × Mat × D → D := seedInverseGradient

example (p : Mat × Mat × D) (v : EU) :
    seedInverseGradient p v = -(p.1 * p.2.2 v * p.1) := seedInverseGradient_apply p v

example : ContDiff ℝ ∞ (seedInverseGradient (n := n) (ι := ι)) :=
  contDiff_seedInverseGradient

example (L : EU ≃L[ℝ] V) : (Mat × Mat × ℝ) × D → Mat := seedWeightedForcing L

example (L : EU ≃L[ℝ] V) : ContDiff ℝ ∞ (seedWeightedForcing L) :=
  contDiff_seedWeightedForcing L

example (L : EU ≃L[ℝ] V) (y A : Mat) (c : ℝ) (W : D) :
    c^2 • seedForcing L (y,A,W) = seedWeightedForcing L ((y,A,c),c • W) :=
  seedWeightedForcing_eq L y A c W

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Set ℝ} {U : Set E} {G : ℝ → E → Mat}
    (hg : LocallySmoothOnProduct J U G)
    (hn : ∀ t ∈ J, ∀ x ∈ U, (G t x).det ≠ 0) :
    LocallySmoothOnProduct J U (fun t x ↦ (G t x)⁻¹) := hg.matrix_inv hn

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
  {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}
  {τ : ℝ≥0∞} {s : ℝ} {T : ℝ≥0}

example (hw : IsKahlerRicciFlowOn w₀ w τ) (e : Chart n X) (L : EU ≃L[ℝ] V)
    (hs : 0 ≤ s) (hτ : ENNReal.ofReal (s+T) < τ) :
    LocallySmoothOnProduct (Icc 0 (T : ℝ)) (L ⁻¹' e.val.target)
      (fun t z ↦ (metricMatrix (w (s+t)) e (L z))⁻¹) :=
  hw.shifted_inverse_smooth e L hs hτ

example {g : ↥(closedForms n X)} (hg : IsKahler g)
    (e : Chart n X) (L : EU ≃L[ℝ] V) {z : EU} (hz : L z ∈ e.val.target) :
    let G := fun x ↦ metricMatrix g e (L x)
    fderiv ℝ (fun x ↦ (G x)⁻¹) z = seedInverseGradient ((G z)⁻¹,G z,fderiv ℝ G z) :=
  seed_inverse_derivative hg e L hz

example (hw : IsKahlerRicciFlowOn w₀ w τ) (e : Chart n X) (L : EU ≃L[ℝ] V)
    (hs : 0 ≤ s) (hτ : ENNReal.ofReal (s+T) < τ) :
    let G := fun t z ↦ metricMatrix (w (s+t)) e (L z)
    let y := fun t z ↦ (G t z)⁻¹
    let J := Icc 0 (T : ℝ)
    let U := L ⁻¹' e.val.target
    LocallySmoothOnProduct J U G ∧ LocallySmoothOnProduct J U y ∧
    ∀ t ∈ J, ∀ z ∈ U, seedPrincipal L (y t z) = complexHeatMatrix L (G t z) ∧
      HasDerivWithinAt (fun r ↦ G r z)
        (matrixLap (seedPrincipal L (y t z)) (fderiv ℝ (fderiv ℝ (G t)) z) +
          seedForcing L (y t z,G t z,fderiv ℝ (G t) z)) J t ∧
      fderiv ℝ (y t) z = seedInverseGradient (y t z,G t z,fderiv ℝ (G t) z) :=
  hw.metric_seed e L hs hτ

example (L : EU ≃L[ℝ] V) :
    ∃ (a : Mat → M) (P : Mat × Mat × D → Mat) (Y : Mat × Mat × D → D),
    ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ Y ∧
    ∀ {u₀ : ↥(closedForms n X)} {u : ℝ → ↥(closedForms n X)} {σ : ℝ≥0∞},
      IsKahlerRicciFlowOn u₀ u σ → ∀ (e : Chart n X) {r : ℝ} {R : ℝ≥0},
      0 ≤ r → ENNReal.ofReal (r+R) < σ →
      let G := fun t z ↦ metricMatrix (u (r+t)) e (L z)
      let y := fun t z ↦ (G t z)⁻¹
      let J := Icc 0 (R : ℝ)
      let U := L ⁻¹' e.val.target
      LocallySmoothOnProduct J U G ∧ LocallySmoothOnProduct J U y ∧
      ∀ t ∈ J, ∀ z ∈ U, a (y t z) = complexHeatMatrix L (G t z) ∧
        HasDerivWithinAt (fun q ↦ G q z)
          (matrixLap (a (y t z)) (fderiv ℝ (fderiv ℝ (G t)) z) +
            P (y t z,G t z,fderiv ℝ (G t) z)) J t ∧
        fderiv ℝ (y t) z = Y (y t z,G t z,fderiv ℝ (G t) z) :=
  exists_metric_seed L

/-- The actual localized forcing is the weighted polynomial at every
time in a nondegenerate closed interval. -/
example (hw : IsKahlerRicciFlowOn w₀ w τ) (e : Chart n X) (L : EU ≃L[ℝ] V)
    (hs : 0 ≤ s) (hτ : ENNReal.ofReal (s+T) < τ) (hT : 0 < T)
    {t : ℝ} (ht : t ∈ Icc 0 (T : ℝ)) {x : EU} (hx : L x ∈ e.val.target) (c : ℝ) :
    let G := fun r z ↦ metricMatrix (w (s+r)) e (L z)
    let y := (G t x)⁻¹
    let A := complexHeatMatrix L (G t x)
    let W := fderiv ℝ (G t) x
    c^2 • (derivWithin (fun r ↦ G r x) (Icc 0 (T : ℝ)) t -
      matrixLap A (fderiv ℝ (fderiv ℝ (G t)) x)) =
        seedWeightedForcing L ((y,G t x,c),c • W) := by
  intro G y A W
  obtain ⟨hA,hd,_⟩ := (hw.metric_seed e L hs hτ).2.2 t ht x hx
  have he := hd.derivWithin (uniqueDiffOn_Icc (NNReal.coe_pos.mpr hT) t ht)
  rw [hA] at he
  change derivWithin (fun r ↦ G r x) (Icc 0 (T : ℝ)) t =
    matrixLap A (fderiv ℝ (fderiv ℝ (G t)) x) + seedForcing L (y,G t x,W) at he
  rw [he,add_sub_cancel_left]
  exact seedWeightedForcing_eq L y (G t x) c W

end KAWA.OpenDomain.MetricSeedTests

assert_no_sorry KAWA.OpenDomain.seedPrincipal
#print axioms KAWA.OpenDomain.seedPrincipal
assert_no_sorry KAWA.OpenDomain.seedPrincipal_apply
#print axioms KAWA.OpenDomain.seedPrincipal_apply
assert_no_sorry KAWA.OpenDomain.contDiff_seedPrincipal
#print axioms KAWA.OpenDomain.contDiff_seedPrincipal
assert_no_sorry KAWA.OpenDomain.seedForcing
#print axioms KAWA.OpenDomain.seedForcing
assert_no_sorry KAWA.OpenDomain.seedForcing_apply
#print axioms KAWA.OpenDomain.seedForcing_apply
assert_no_sorry KAWA.OpenDomain.contDiff_seedForcing
#print axioms KAWA.OpenDomain.contDiff_seedForcing
assert_no_sorry KAWA.OpenDomain.seedInverseGradient
#print axioms KAWA.OpenDomain.seedInverseGradient
assert_no_sorry KAWA.OpenDomain.seedInverseGradient_apply
#print axioms KAWA.OpenDomain.seedInverseGradient_apply
assert_no_sorry KAWA.OpenDomain.contDiff_seedInverseGradient
#print axioms KAWA.OpenDomain.contDiff_seedInverseGradient
assert_no_sorry KAWA.LocallySmoothOnProduct.matrix_inv
#print axioms KAWA.LocallySmoothOnProduct.matrix_inv
assert_no_sorry KAWA.OpenDomain.IsKahlerRicciFlowOn.shifted_inverse_smooth
#print axioms KAWA.OpenDomain.IsKahlerRicciFlowOn.shifted_inverse_smooth
assert_no_sorry KAWA.OpenDomain.seed_inverse_derivative
#print axioms KAWA.OpenDomain.seed_inverse_derivative
assert_no_sorry KAWA.OpenDomain.seedWeightedForcing
#print axioms KAWA.OpenDomain.seedWeightedForcing
assert_no_sorry KAWA.OpenDomain.contDiff_seedWeightedForcing
#print axioms KAWA.OpenDomain.contDiff_seedWeightedForcing
assert_no_sorry KAWA.OpenDomain.seedWeightedForcing_eq
#print axioms KAWA.OpenDomain.seedWeightedForcing_eq
assert_no_sorry KAWA.OpenDomain.IsKahlerRicciFlowOn.metric_seed
#print axioms KAWA.OpenDomain.IsKahlerRicciFlowOn.metric_seed
assert_no_sorry KAWA.OpenDomain.exists_metric_seed
#print axioms KAWA.OpenDomain.exists_metric_seed
