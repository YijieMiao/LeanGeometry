module

public import LogBoundsMetric
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Uniform coordinate derivatives of the potential speed

KAWA (3.5) and Theorem 3.6, pp. 12 and 17. Use a compact family of
positive definite matrices to bound the full real derivatives of log
determinant. No regularity across the boundary of a chart is needed.
-/

public section
noncomputable section
namespace KAWA
open Complex Matrix Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder Topology ENNReal

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1400000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem log_metric_compact (B : ℝ) :
    ∃ K : Set Mat, IsCompact K ∧ (∀ A ∈ K, 0 < A.det.re) ∧
      ∀ G : Mat, G.PosDef → ‖G‖ ≤ B → ‖G⁻¹‖ ≤ B → G ∈ K := by
  let S := Metric.closedBall (0 : Mat × Mat) B ∩
    {p : Mat × Mat | p.1.PosSemidef ∧ p.1 * p.2 = 1}
  have hp : IsClosed {A : Mat | A.PosSemidef} := isClosed_setOfPred_posSemidef
  have hc : IsClosed {p : Mat × Mat | p.1 * p.2 = 1} :=
    isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
  have hS : IsCompact S := (isCompact_closedBall (0 : Mat × Mat) B).inter_right
    ((hp.preimage continuous_fst).inter hc)
  refine ⟨Prod.fst '' S,hS.image continuous_fst,?_,?_⟩
  · rintro _ ⟨⟨G,H⟩,⟨_,hp',hi⟩,rfl⟩
    have hu : IsUnit G := (Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_right_inverse hi)
    exact (Complex.pos_iff.mp (hp'.posDef_iff_isUnit.mpr hu).det_pos).1
  · intro G hG hB hB'
    refine ⟨(G,G⁻¹), ⟨?_,hG.posSemidef, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hG.det_pos.ne')⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le hB hB'

private theorem real_det_smooth : ContDiff ℝ ∞ (fun A : Mat ↦ A.det.re) := by
  refine Complex.reCLM.contDiff.comp (g := Complex.reCLM) (f := fun A : Mat ↦ A.det) ?_
  simp only [Matrix.det_apply']
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ ?_)
  exact (Matrix.entryLinearMap ℝ ℂ (σ i) i).toContinuousLinearMap.contDiff

private theorem smooth_jet_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U K : Set E} (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) :
    ∃ C : ℝ, ∀ i ≤ j, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ i f U x‖ ≤ C := by
  choose C hC using fun i : ℕ ↦ hk.exists_bound_of_continuousOn
    ((hf.continuousOn_iteratedFDerivWithin (m := i) (by simp) hu.uniqueDiffOn).mono hs)
  refine ⟨∑ i ∈ Finset.range (j+1), |C i|,?_⟩
  intro i hi x hx
  exact ((hC i x hx).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun a ↦ |C a|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

theorem log_coordinate_bound_of_comparison (hb : IsKahler b)
    {T N : ℝ} (hT : 0 < T) (hN : 0 < N) (Ω : PositiveVolume n X) (e : Chart n X)
    {K : Set V} (hk : IsCompact K) (hs : K ⊆ e.val.target) (j : ℕ) :
    ∃ C : ℝ, ∀ w : ℝ → ↥(closedForms n X), IsKahlerRicciFlow b w T →
      (∀ t ∈ Ico 0 T, ∀ (i : Chart n X) z, z ∈ i.val.target → ∀ v : V,
        N⁻¹ * b.val i z ![v,I • v] ≤ (w t).val i z ![v,I • v] ∧
        (w t).val i z ![v,I • v] ≤ N * b.val i z ![v,I • v]) →
      ∀ t ∈ Ico 0 T, ∀ z ∈ K, ‖iteratedFDeriv ℝ j (kahlerLog (w t) Ω ∘ e.val.symm) z‖ ≤ C := by
  choose C hC using fun i : ℕ ↦ metric_coordinate_bound_of_comparison hb hT hN e hk hs i
  let D := max 1 (∑ i ∈ Finset.range (j+1), |C i|)
  let U : Set Mat := {A | 0 < A.det.re}
  let F := fun A : Mat ↦ Real.log ((n.factorial : ℝ) * A.det.re)
  have hU : IsOpen U := isOpen_lt continuous_const (real_det_smooth (n := n)).continuous
  have hF : ContDiffOn ℝ ∞ F U := by
    apply hU.contDiffOn_iff.mpr
    intro A hA
    exact (contDiffAt_const.mul (real_det_smooth (n := n)).contDiffAt).log
      (mul_pos (factorial_pos_real n) hA).ne'
  obtain ⟨B,_,hB⟩ := exists_metric_inverse_bound hb e hk hs hN
  obtain ⟨L,hL,hp,hkL⟩ := log_metric_compact (n := n) B
  obtain ⟨A,hA⟩ := smooth_jet_bound hU hL (fun _ ha ↦ hp _ ha) hF j
  have hΩ : ContDiffOn ℝ ∞ (Real.log ∘ Ω.density e) e.val.target :=
    e.val.open_target.contDiffOn_iff.mpr (fun _ hz ↦ volume_log_smooth Ω e hz)
  obtain ⟨R,hR⟩ := smooth_jet_bound e.val.open_target hk hs hΩ j
  refine ⟨j.factorial * A * D ^ j + R,?_⟩
  intro w hw hc t ht z hz
  have ht' := hw.2.2.choose t ht
  let g := metricMatrix (w t) e
  have hg : ContDiffOn ℝ ∞ g e.val.target :=
    e.val.open_target.contDiffOn_iff.mpr (fun _ hy ↦ metricMatrix_smooth (w t) e hy)
  have hmap : MapsTo g e.val.target U := fun _ hy ↦ metricMatrix_det_pos ht' e hy
  have hmem : g z ∈ L := by
    obtain ⟨h₁,h₂⟩ := hB _ ht' z hz (hc t ht e z (hs hz))
    exact hkL _ (metricMatrix_posDef ht' e (hs hz)) h₁ h₂
  have hD (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i g e.val.target z‖ ≤ D ^ i := by
    rw [iteratedFDerivWithin_of_isOpen _ e.val.open_target (hs hz)]
    refine ((hC i w hw hc t ht z hz).trans (le_abs_self _)).trans ?_
    exact ((Finset.single_le_sum (f := fun a ↦ |C a|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hij))).trans (le_max_right _ _)).trans
        (le_self_pow₀ (le_max_left _ _) (Nat.ne_of_gt hi))
  have hl := norm_iteratedFDerivWithin_comp_le hF hg (n := j) (by simp)
    hU.uniqueDiffOn e.val.open_target.uniqueDiffOn hmap (hs hz)
    (fun i hi ↦ hA i hi _ hmem) hD
  have hr := hR j le_rfl z hz
  rw [iteratedFDerivWithin_of_isOpen _ e.val.open_target (hs hz)] at hl hr
  have he : kahlerLog (w t) Ω ∘ e.val.symm =ᶠ[𝓝 z] (F ∘ g) - (Real.log ∘ Ω.density e) := by
    filter_upwards [e.val.open_target.mem_nhds (hs hz)] with y hy
    rw [Function.comp_apply,kahlerLog_chart ht' Ω e hy,Real.log_div
      (mul_pos (factorial_pos_real n) (metricMatrix_det_pos ht' e hy)).ne'
      (Ω.positive e y hy).ne']
    rfl
  have hl' := e.val.open_target.contDiffOn_iff.mp (hF.comp hg hmap) (hs hz)
  rw [(he.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds,iteratedFDeriv_sub_apply (i := j) (hl'.of_le (by simp))
    ((volume_log_smooth Ω e (hs hz)).of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add hl hr)

theorem initial_log_coordinate_bound (hb : IsKahler b) (hpos : 0 < flowTime b)
    (hgap : flowTime b < classTime n X b (firstChernClass b hb)) (Ω : PositiveVolume n X) (e : Chart n X)
    {K : Set V} (hk : IsCompact K) (hs : K ⊆ e.val.target) (j : ℕ) :
    let T := (flowTime b).toReal
    ∃ C : ℝ, ∀ w : ℝ → ↥(closedForms n X), IsKahlerRicciFlow b w T →
      ∀ t ∈ Ico 0 T, ∀ z ∈ K, ‖iteratedFDeriv ℝ j (kahlerLog (w t) Ω ∘ e.val.symm) z‖ ≤ C := by
  intro T
  obtain ⟨N,hN,hcmp⟩ := initial_metric_equivalence hb hpos hgap
  have hT : 0 < T := ENNReal.toReal_pos hpos.ne' (ne_top_of_lt hgap)
  obtain ⟨C,hC⟩ := log_coordinate_bound_of_comparison hb hT hN Ω e hk hs j
  exact ⟨C,fun w hw ↦ hC w hw (hcmp w hw)⟩

end KAWA
