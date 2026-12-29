module

public import MetricSeedPolynomialWeight
public import MetricSeedInverse
import all OpenMetricClock

/-!
# Smooth system for the actual translated metric and its inverse

For the local estimates of Tosatti, KAWA lecture notes v5, Theorem
3.11, p. 23, the system is valid on the whole preimage of the chart.
Every time derivative is taken relative to the closed interval. The
coefficient maps are chosen before the flow and its time interval.
-/

public section
noncomputable section
namespace KAWA.OpenDomain
open Matrix Complex Set Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder NNReal ENNReal
open DifferentialGeometry.Analysis.Parabolic.Euclidean

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1800000

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
  {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}
  {τ : ℝ≥0∞} {s : ℝ} {T : ℝ≥0}

local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => Matrix ι ι ℝ
local notation "D" => SourceLinearMap EU Mat

private theorem uncut_equation (hw : IsKahlerRicciFlowOn w₀ w τ)
    (e : Chart n X) (L : EU ≃L[ℝ] V) (hs : 0 ≤ s) (hτ : ENNReal.ofReal (s+T) < τ)
    {t : ℝ} (ht : t ∈ Icc 0 (T : ℝ)) {z : EU} (hz : L z ∈ e.val.target) :
    let G := fun t y ↦ metricMatrix (w (s+t)) e (L y)
    HasDerivWithinAt (fun r ↦ G r z)
      (matrixLap (complexHeatMatrix L (G t z)) (fderiv ℝ (fderiv ℝ (G t)) z) +
        coordinateSource L G t z) (Icc 0 (T : ℝ)) t := by
  have h := hw.profile_equation e L hz hs hτ ht (b := fun _ ↦ 0) contDiffAt_const
  have h₀ (A : M) : matrixLap A (0 : EU →L[ℝ] EU →L[ℝ] Mat) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    exact smul_zero (A i j)
  simp only [sub_zero,fderiv_fun_const,Pi.zero_apply,fderiv_zero] at h
  erw [h₀,add_zero] at h
  exact h

/-- The same three smooth maps work on every admissible closed time
interval. The equation includes the initial and terminal derivatives
within the interval, even for a time translation starting at zero. -/
theorem IsKahlerRicciFlowOn.metric_seed (hw : IsKahlerRicciFlowOn w₀ w τ)
    (e : Chart n X) (L : EU ≃L[ℝ] V) (hs : 0 ≤ s) (hτ : ENNReal.ofReal (s+T) < τ) :
    let G := fun t z ↦ metricMatrix (w (s+t)) e (L z)
    let y := fun t z ↦ (G t z)⁻¹
    let J := Icc 0 (T : ℝ)
    let U := L ⁻¹' e.val.target
    LocallySmoothOnProduct J U G ∧ LocallySmoothOnProduct J U y ∧
    ∀ t ∈ J, ∀ z ∈ U, seedPrincipal L (y t z) = complexHeatMatrix L (G t z) ∧
      HasDerivWithinAt (fun r ↦ G r z)
        (matrixLap (seedPrincipal L (y t z)) (fderiv ℝ (fderiv ℝ (G t)) z) +
          seedForcing L (y t z,G t z,fderiv ℝ (G t) z)) J t ∧
      fderiv ℝ (y t) z = seedInverseGradient (y t z,G t z,fderiv ℝ (G t) z) := by
  intro G y J U
  refine ⟨hw.shifted_metric_smooth e L hs hτ,hw.shifted_inverse_smooth e L hs hτ,?_⟩
  intro t ht z hz
  have hg := flow_slice hw (add_nonneg hs ht.1)
    ((ENNReal.ofReal_mono (add_le_add_right ht.2 s)).trans_lt hτ)
  refine ⟨seedPrincipal_apply L (G t z),?_,seed_inverse_derivative hg e L hz⟩
  dsimp only [y]
  erw [seedPrincipal_apply,seedForcing_apply]
  exact uncut_equation hw e L hs hτ ht hz

/-- The smooth maps can be selected uniformly for all flows and charts.
In particular neither compactness of X nor a numerical time bound is
required for these identities. -/
theorem exists_metric_seed (L : EU ≃L[ℝ] V) :
    ∃ (a : Mat → M) (P : Mat × Mat × D → Mat) (Y : Mat × Mat × D → D),
    ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ Y ∧
    ∀ {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {τ : ℝ≥0∞},
      IsKahlerRicciFlowOn w₀ w τ → ∀ (e : Chart n X) {s : ℝ} {T : ℝ≥0},
      0 ≤ s → ENNReal.ofReal (s+T) < τ →
      let G := fun t z ↦ metricMatrix (w (s+t)) e (L z)
      let y := fun t z ↦ (G t z)⁻¹
      let J := Icc 0 (T : ℝ)
      let U := L ⁻¹' e.val.target
      LocallySmoothOnProduct J U G ∧ LocallySmoothOnProduct J U y ∧
      ∀ t ∈ J, ∀ z ∈ U, a (y t z) = complexHeatMatrix L (G t z) ∧
        HasDerivWithinAt (fun r ↦ G r z)
          (matrixLap (a (y t z)) (fderiv ℝ (fderiv ℝ (G t)) z) +
            P (y t z,G t z,fderiv ℝ (G t) z)) J t ∧
        fderiv ℝ (y t) z = Y (y t z,G t z,fderiv ℝ (G t) z) := by
  refine ⟨seedPrincipal L,seedForcing L,seedInverseGradient,contDiff_seedPrincipal L,
    contDiff_seedForcing L,contDiff_seedInverseGradient,?_⟩
  intro w₀ w τ hw e s T hs hτ
  exact hw.metric_seed e L hs hτ

end KAWA.OpenDomain
