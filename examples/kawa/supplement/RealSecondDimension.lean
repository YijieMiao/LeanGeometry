module

public import RealSecondCompact
public import DimensionHeat

/-!
# Removing the choice of Euclidean model from conditional globalization

Dimension zero has no components of positive covariant rank. For a
positive-dimensional chart, use a finite ordinal of the real dimension.
The Hessian assumption remains explicit in the positive-dimensional case.
-/

public section
noncomputable section
namespace KAWA.OpenDomain
open Matrix Complex Set RealChart KAWA.Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder NNReal ENNReal

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1800000

section Zero

local notation "V₀" => (Fin 0 → ℂ)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 0 → ℂ) X]

private theorem zero_rank (g : V₀ →L[ℝ] V₀ →L[ℝ] ℝ) {j : ℕ} (T : V₀ [×(2+j)]→L[ℝ] ℝ) :
    metricNorm g T = 0 := by
  have h (m : Fin (2+j) → V₀) : T m = 0 :=
    T.map_coord_zero ⟨0,by omega⟩ (Subsingleton.elim _ _)
  unfold metricNorm
  split
  · simp [frameNorm,h]
  · rfl

/-- No intrinsic derivative contributes in complex dimension zero,
at any order and for any pair of forms. -/
theorem intrinsicSize_zero_dimension (b w : ↥(closedForms 0 X)) (k : ℕ) (x : X) :
    intrinsicSize b w k x = 0 := by
  simp [intrinsicSize,realJetSize,zero_rank]

end Zero

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "EU(" m ")" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Hess(" m ")" => SourceLinearMap EU(m) (SourceLinearMap EU(m) Mat)

/-- It suffices to prove the coordinate estimate with nonempty Euclidean
index sets in positive complex dimension. The conclusion applies in
arbitrary dimension and makes no choice of coordinates. -/
theorem intrinsic_second_of_positive_coordinates (hb : IsKahler b)
    {U K : Set X} (hu : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    {N : ℝ} (hN : 0 < N)
    (hcoord : n ≠ 0 → ∀ m : ℕ, 0 < m → ∀ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] V)
      (e : Chart n X) (o : EuclideanSpace ℝ (Fin m)) {r R : ℝ}, 0 < r → r < R →
      MapsTo L (Metric.closedBall o R) e.val.target →
      (∀ y ∈ Metric.closedBall o R, e.val.symm (L y) ∈ U) →
      ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x ∈ Metric.closedBall o r,
        ‖(show Hess(m) from fderiv ℝ (fderiv ℝ (metricMatrix (w t) e ∘ L)) x)‖ ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t →
          ‖(show Hess(m) from fderiv ℝ (fderiv ℝ (metricMatrix (w t) e ∘ L)) x)‖ ≤ C ε)) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x ∈ K,
        intrinsicSize b (w t) 2 x ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → intrinsicSize b (w t) 2 x ≤ C ε) := by
  by_cases hn : n = 0
  · subst n
    refine ⟨fun _ => 0,?_⟩
    intro w₀ hw₀
    refine ⟨0,?_⟩
    intro τ w hw hc t ht ht' x hx
    simp [intrinsicSize_zero_dimension]
  · obtain ⟨m,hm,⟨L⟩⟩ := exists_real_coordinates n hn
    exact intrinsic_second_of_coordinate_hessian hb hu hk hku hN L (hcoord hn m hm L)

end KAWA.OpenDomain
