module

public import MetricProfile
public import OpenLowerFields
public import OpenInitial
public import SemiCutoff

/-!
# Uniform lower data for the squared metric cutoff

All constants are chosen on a fixed coordinate ball. The evolving metric
enters through only the first order and parabolic bounds of LowerFields.
-/


public section
noncomputable section
namespace KAWA.OpenDomain
open Matrix Complex Set Filter KAWA.Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1800000

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => Matrix ι ι ℝ
local notation "D" => SourceLinearMap EU Mat
local notation "Der" => SourceLinearMap V Mat
local notation "d(" i ")" => (Pi.single (i : Fin n) (1 : ℂ))
local notation "H(" g "," z ")" => fderiv ℝ (fderiv ℝ g) z

variable [DecidableEq ι] [Nonempty ι]
local notation "J(" t ")" => Icc (0 : ℝ) (t : ℝ)
local notation "PP" => ParabolicPoint EU

omit [DecidableEq ι] [Nonempty ι] in
/-- Lower data of a fixed profile on a closed piece, including its
Hessian paired with the variable principal symbol. -/
theorem profile_lower {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Set M) (hk : IsCompact K) (B : ℝ≥0) (o : EU) (r : ℝ)
    (b : EU → F) (hb : ∀ z ∈ Metric.closedBall o r, ContDiffAt ℝ 3 b z) :
    ∃ C : ℝ≥0, ∀ (S : Set PP), (∀ p ∈ S, p.space ∈ Metric.closedBall o r) →
      ∀ (a : PP → M), MapsTo a S K →
      (∀ i j, LipschitzOnWith B (fun p ↦ a p i j) S) →
      Controlled (1/2) C S (fun p ↦ b p.space) ∧
      Controlled (1/2) C S (fun p ↦ fderiv ℝ b p.space) ∧
      Controlled (1/2) C S (fun p ↦ matrixLap (a p) H(b,p.space)) ∧
      LipschitzOnWith C (fun p ↦ b p.space) S := by
  obtain ⟨A,hA⟩ := initial_control K hk B (α := 1/2) (by norm_num) o r b hb
  have hd : ContDiffOn ℝ 1 b (Metric.closedBall o r) :=
    fun z hz ↦ ((hb z hz).of_le (by norm_num)).contDiffWithinAt
  obtain ⟨L,hL⟩ := hd.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall o r) (isCompact_closedBall o r)
  let U := ContinuousLinearMap.fst ℝ F (EU →L[ℝ] F)
  let W := ContinuousLinearMap.snd ℝ F (EU →L[ℝ] F)
  refine ⟨max (max (‖U‖₊*A) (‖W‖₊*A)) (max A L),?_⟩
  intro S hS a ha hl
  obtain ⟨hu,_,hw⟩ := hA S hS a ha hl
  refine ⟨(hu.clm U).mono Subset.rfl ((le_max_left _ _).trans (le_max_left _ _)),
    (hu.clm W).mono Subset.rfl ((le_max_right _ _).trans (le_max_left _ _)),
    hw.mono Subset.rfl ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  apply LipschitzOnWith.weaken _ ((le_max_right _ _).trans (le_max_right _ _))
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun p hp q hq ↦ ?_
  exact (hL.dist_le_mul _ (hS p hp) _ (hS q hq)).trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) L.coe_nonneg)

end KAWA.OpenDomain
