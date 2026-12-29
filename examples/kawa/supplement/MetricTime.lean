module

public import MetricCylinder
public import OpenLowerFieldsComparison
public import OpenFields
public import FreezeInteriorRadius
import all LeanGeometry.KahlerRicciFlow.FlowClass
import Mathlib.Tactic.Linarith

/-!
# Time windows for the full second derivative estimate

The radius and the elapsed time never depend on the terminal time.
At early times we remove the initial metric. On later intervals and
for a given delay the time cutoff starts before evaluation.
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

variable {n : ℕ} {ι : Type} [Fintype ι]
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


variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]

local notation "B₂" => SourceLinearMap EU D

variable [SigmaCompactSpace X] {b : ↥(closedForms n X)}

theorem chart_spatial_jets_of_comparison (k : ℕ) (hb : IsKahler b)
    {U : Set X} (hu : IsOpen U) (e : Chart n X) (L : EU ≃L[ℝ] V) (o : EU)
    {r R : ℝ} (hr : r < R) (hs : MapsTo L (Metric.closedBall o R) e.val.target)
    (hin : ∀ y ∈ Metric.closedBall o R, e.val.symm (L y) ∈ U)
    {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x ∈ Metric.closedBall o r, ∀ j ≤ k,
        ‖iteratedFDeriv ℝ j (metricMatrix (w t) e ∘ L) x‖ ≤ C₀ ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ t →
          ‖iteratedFDeriv ℝ j (metricMatrix (w t) e ∘ L) x‖ ≤ C ε := by
  obtain ⟨m,hrm,hmR⟩ := exists_between hr
  obtain ⟨K,hk,hK,B,hB⟩ := lower_fields_of_comparison hb hu e L o hmR hs hin hN
  have hsm (A : ℝ≥0) := metric_spatial_jet_bounds k K hk hK e L o m A
  have hgap : 0 < (m-r).toNNReal := Real.toNNReal_pos.mpr (sub_pos.mpr hrm)
  choose ρ hw hρ using fun A : ℝ≥0 ↦
    ((hsm A).and (Ioo_mem_nhdsGT hgap)).exists
  choose W hW hc using hw
  have sub (x) (hx : x ∈ Metric.closedBall o r) (A : ℝ≥0) :
      Metric.closedBall x (ρ A : ℝ) ⊆ Metric.closedBall o m := by
    have hle : (ρ A : ℝ) ≤ m-r :=
      (NNReal.coe_le_coe.mpr (hρ A).2.le).trans_eq (congrArg NNReal.toReal (Real.toNNReal_of_nonneg (sub_pos.mpr hrm).le))
    intro z hz
    exact Metric.mem_closedBall.mpr ((dist_triangle z x o).trans
      (by linarith only [hle,Metric.mem_closedBall.mp hx,Metric.mem_closedBall.mp hz]))
  have he (x) (hx : x ∈ Metric.closedBall o r) (A : ℝ≥0) :
      MapsTo L (Metric.closedBall x (ρ A : ℝ)) e.val.target :=
    hs.mono_left ((sub x hx A).trans (Metric.closedBall_subset_closedBall hmR.le))
  let d := fun ε : ℝ ↦ min ((ε/2).toNNReal) (W (B (ε/2)))
  choose C hC using fun ε : ℝ ↦ hc (B (ε/2)) (d ε) (fun _ ↦ 0)
    (fun _ _ ↦ contDiffAt_const)
  refine ⟨fun ε ↦ C ε,?_⟩
  intro w₀ hp
  obtain ⟨A,hA⟩ := hB w₀ hp
  let J₀ := metricMatrix w₀ e ∘ L
  have hJ (z) (hz : z ∈ Metric.closedBall o m) : ContDiffAt ℝ ∞ J₀ z :=
    (metricMatrix_smooth _ e (hs (Metric.closedBall_subset_closedBall hmR.le hz))).comp z L.contDiff.contDiffAt
  obtain ⟨M₀,h₀⟩ := hc A 0 J₀ hJ
  let δ := W A
  have hδ : 0 < δ := hW A
  refine ⟨max (M₀ : ℝ) (C δ : ℝ),?_⟩
  intro τ w hw hcmp t ht ht' x hx j hj
  have hdel (ε : ℝ) (hε : 0 < ε) (hεt : ε ≤ t) :
      ‖iteratedFDeriv ℝ j (metricMatrix (w t) e ∘ L) x‖ ≤ (C ε : ℝ) := by
    have hpos := half_pos hε
    have hd : 0 < d ε := lt_min (Real.toNNReal_pos.mpr hpos) (hW _)
    have hd' : (d ε : ℝ) ≤ ε / 2 :=
      (NNReal.coe_le_coe.mpr (min_le_left _ _)).trans_eq (congrArg NNReal.toReal (Real.toNNReal_of_nonneg hpos.le))
    let s := t - (d ε : ℝ)
    have hs : ε/2 ≤ s := by unfold s; linarith
    have heq : s + d ε = t := sub_add_cancel _ _
    have hτ : ENNReal.ofReal (s + d ε) < τ := by rwa [heq]
    have hg := (hA τ w hw hcmp x _ _ s (sub x hx (B (ε/2))) (hpos.le.trans hs) hτ).2
      _ hpos hs
    have hv := hC ε x (sub x hx _) (he x hx _) _ hd (min_le_right _ _)
      s (hpos.le.trans hs) _ _ _ hw hτ hg (fun hf ↦ (hd.ne' hf).elim)
      _ le_rfl le_rfl j hj
    simp only [heq] at hv
    exact hv
  refine ⟨?_,hdel⟩
  rcases le_total δ.val t with hlate|hearly
  · exact (hdel δ (NNReal.coe_pos.mpr hδ) hlate).trans (le_max_right _ _)
  apply le_max_of_le_left
  obtain ⟨S,hs₀,hτ⟩ := KAWA.IsKahlerRicciFlowOn.finite_interval ht ht'
  have hS := ht.trans_lt hs₀.2
  obtain ⟨m',htm,hmS⟩ := exists_between hs₀.2
  have hm' := ht.trans_lt htm
  let T := min m'.toNNReal δ
  have hT : 0 < T := lt_min (Real.toNNReal_pos.mpr hm') hδ
  have hTS : (T:ℝ) < S :=
    ((NNReal.coe_le_coe.mpr (min_le_left _ _)).trans_eq (congrArg NNReal.toReal (Real.toNNReal_of_nonneg hm'.le))).trans_lt hmS
  have htt : t ≤ T := by
    rw [show T = min m'.toNNReal δ from rfl,NNReal.coe_min,Real.toNNReal_of_nonneg hm'.le]
    exact le_min htm.le hearly
  have hτ' : ENNReal.ofReal (0 + T) < τ := by
    rw [zero_add]
    exact (ENNReal.ofReal_lt_ofReal_iff hS |>.mpr hTS).trans_le hτ
  have hinit : w 0 = w₀ := (hw S hS hτ).2.1
  have hg := (hA τ w hw hcmp x _ T 0 (sub x hx A) le_rfl hτ').1
  have hv := h₀ x (sub x hx A) (he x hx A) T hT (min_le_right _ _) 0 le_rfl
    _ _ _ hw hτ' hg (fun _ z _ ↦ by simp only [zero_add,hinit,J₀]) t ht htt j hj
  simp only [zero_add] at hv
  exact hv

end KAWA.OpenDomain
