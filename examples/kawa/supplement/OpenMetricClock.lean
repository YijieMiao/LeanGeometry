module

public import MetricClock
public import OpenChart
import all MetricClock
import all LeanGeometry.KahlerRicciFlow.FlowClass
import LeanGeometry.KahlerRicciFlow.ShiftJets
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Parabolic estimates on a possibly noncompact Kähler domain

The metric equation and the local Lipschitz estimate use only the flow
on the domain. In the application to Tosatti, KAWA, Theorem 3.11, p. 23,
the domain can be the open set itself equipped with its own charts.
The flow need not be continued across the spatial boundary.
-/

public section
noncomputable section
namespace KAWA.OpenDomain
open Matrix Complex Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1400000
variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "b(" i ")" => (Pi.single (i : Fin n) (1 : ℂ))

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
  {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ}

/-- Mixed Wirtinger form of the metric equation in a holomorphic chart. -/
theorem IsKahlerRicciFlow.hasDerivWithinAt_metricMatrix_mixed
    (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ico 0 T)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let g := metricMatrix (w t) e
    HasDerivWithinAt (fun s ↦ metricMatrix (w s) e z)
      ((∑ k, ∑ l, (g z)⁻¹ k l •
        wirtingerBar (fun y ↦ wirtinger g y b(k)) z b(l)) +
        metricHeatSource (g z) (fderiv ℝ g z)) (Ico 0 T) t := by
  intro g
  have hp := hw.2.2.choose t ht
  have h := hw.hasDerivWithinAt_metricMatrix ht hp e hz
  rw [← ricciForm_matrix_contracted hp e hz] at h
  simp only [loweredCurvature_product hp e hz, smul_add, smul_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, neg_add, neg_neg] at h
  exact h

/-- Real-coordinate metric system, including the derivative at zero.
The source uses the chart differential before the constant linear change
of variables. The matrix `complexHeatMatrix` is positive definite. -/
theorem IsKahlerRicciFlow.hasDerivWithinAt_metricMatrix_heat
    (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ico 0 T)
    (e : Chart n X) (L : EU ≃L[ℝ] V) {x : EU} (hz : L x ∈ e.val.target) :
    let g := metricMatrix (w t) e
    HasDerivWithinAt (fun s ↦ metricMatrix (w s) e (L x))
      (matrixLap (complexHeatMatrix L (g (L x))) (fderiv ℝ (fderiv ℝ (g ∘ L)) x) +
        metricHeatSource (g (L x)) (fderiv ℝ g (L x))) (Ico 0 T) t := by
  intro g
  have hp := hw.2.2.choose t ht
  have hg : ContDiffAt ℝ 2 g (L x) := (metricMatrix_smooth (w t) e hz).of_le (by simp)
  have hA : (g (L x)).PosDef := metricMatrix_posDef hp e hz
  erw [matrixLap_complexHeatMatrix_vector L hA hg]
  exact hw.hasDerivWithinAt_metricMatrix_mixed ht e hz

variable {b : ↥(closedForms n X)} {τ : ℝ≥0∞} [DecidableEq ι]

private theorem flow_slice {z : ℝ} (hw : IsKahlerRicciFlowOn w₀ w τ) (hz : 0 ≤ z)
    (hz' : ENNReal.ofReal z < τ) : IsKahler (w z) := by
  obtain ⟨T,hzT,hT⟩ := KAWA.IsKahlerRicciFlowOn.finite_interval hz hz'
  exact (hw T (hz.trans_lt hzT.2) hT).2.2.choose z hzT

private theorem exists_clock_on_interval {r R : ℝ} (hr : r < R) (e : Chart n X)
    (L : EU ≃L[ℝ] V) (o : EU) (hs : MapsTo L (Metric.ball o R) e.val.target)
    (M : ℝ≥0) (D : ℝ) :
    ∃ C : ℝ≥0, ∀ w₀ : ↥(closedForms n X), ∀ τ, ∀ w, IsKahlerRicciFlowOn w₀ w τ →
      ∀ J : Set ℝ, J.OrdConnected → (∀ t ∈ J, 0 ≤ t ∧ ENNReal.ofReal t < τ) →
      (∀ t ∈ J, ∀ y ∈ Metric.ball o R,
        ‖metricMatrix (w t) e (L y)‖ ≤ M ∧ ‖(metricMatrix (w t) e (L y))⁻¹‖ ≤ M) →
      (∀ t ∈ J, ∀ y ∈ Metric.ball o R, ‖iteratedFDeriv ℝ 1 ((w t).val e) (L y)‖ ≤ D) →
      LipschitzOnWith C (fun p : ParabolicPoint EU ↦ metricMatrix (w p.time) e (L p.space))
        (parabolicCylinder J (Metric.closedBall o r)) := by
  let B := ‖formMatrixMap (n := n)‖₊ * D.toNNReal
  obtain ⟨S,hS⟩ := source_bound (n := n) (max M B)
  obtain ⟨Λ,hΛ⟩ := diagonal_bound L M
  obtain ⟨C,hC⟩ := Interior.exists_interior_clock (ι := ι) (F := Mat) hr Λ S M
    (B * ‖L.toContinuousLinearMap‖₊)
  refine ⟨C,?_⟩
  intro a τ w hw J hj ht hM hD
  let G := fun t ↦ metricMatrix (w t) e
  have hb (t : ℝ) (h : t ∈ J) (x : EU) (hx : x ∈ Metric.ball o R) :
      ‖(show CoeffMap V Mat from fderiv ℝ (G t) (L x))‖ ≤ B := by
    apply (form_derivative_le (w t) e (hs hx)).trans
    exact mul_le_mul_of_nonneg_left ((hD t h x hx).trans (Real.le_coe_toNNReal D))
      (norm_nonneg _)
  have hg (t : ℝ) (x : EU) (hx : x ∈ Metric.ball o R) :
      ContDiffAt ℝ 2 (G t) (L x) := (metricMatrix_smooth _ e (hs hx)).of_le (by simp)
  have hL (t : ℝ) (h : t ∈ J) :
      LipschitzOnWith (B * ‖L.toContinuousLinearMap‖₊) (G t ∘ L) (Metric.ball o R) := by
    apply (convex_ball o R).lipschitzOnWith_of_nnNorm_fderiv_le
      (𝕜 := ℝ) (fun x hx ↦ ((hg t x hx).comp x L.contDiff.contDiffAt).differentiableAt two_ne_zero)
    intro x hx
    apply NNReal.coe_le_coe.mp
    rw [((hg t x hx).differentiableAt two_ne_zero).hasFDerivAt.comp x
      L.toContinuousLinearMap.hasFDerivAt |>.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hb t h x hx) (norm_nonneg _))
  have hQ (t : ℝ) (h : t ∈ J) (x : EU) (hx : x ∈ Metric.ball o R) :
      (complexHeatMatrix L (G t (L x))).PosDef :=
    complexHeatMatrix_posDef L (metricMatrix_posDef
      (flow_slice hw (ht t h).1 (ht t h).2) e (hs hx))
  have hS' (t : ℝ) (h : t ∈ J) (x : EU) (hx : x ∈ Metric.ball o R) :
      ‖metricHeatSource (G t (L x)) (fderiv ℝ (G t) (L x))‖ ≤ S := by
    apply hS
    · exact (hM t h x hx).2.trans (NNReal.coe_le_coe.mpr (le_max_left M B))
    · exact (hb t h x hx).trans (NNReal.coe_le_coe.mpr (le_max_right M B))
  suffices hh : ∀ t ∈ J, ∀ x ∈ Metric.ball o R,
      HasDerivWithinAt (fun z ↦ G z (L x))
        (matrixLap (complexHeatMatrix L (G t (L x))) (fderiv ℝ (fderiv ℝ (G t ∘ L)) x) +
          metricHeatSource (G t (L x)) (fderiv ℝ (G t) (L x))) J t by
    exact (hC o J hj (fun t x ↦ complexHeatMatrix L (G t (L x))) (fun t ↦ G t ∘ L)
      (fun t x ↦ metricHeatSource (G t (L x)) (fderiv ℝ (G t) (L x))) hL
      (fun t h x hx ↦ (hM t h x hx).1) hQ (fun t h x hx ↦ hΛ _ (hM t h x hx).2)
      hS' (fun t _ x hx ↦ (hg t x hx).comp x L.contDiff.contDiffAt) hh).2
  intro t h x hx
  obtain ⟨T,htT,hT⟩ := KAWA.IsKahlerRicciFlowOn.finite_interval (ht t h).1 (ht t h).2
  have hw' := hw T ((ht t h).1.trans_lt htT.2) hT
  apply (hw'.hasDerivWithinAt_metricMatrix_heat htT e L (hs hx)).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htT.2)]
    with z hz hz' using ⟨(ht z hz).1, hz'⟩

/-- Uniform parabolic Lipschitz control of all metric entries in the real
coordinates `L`. The interval is the entire half-open lifespan, allowed
to be infinite. Both estimates follow from comparison on the open set
alone for a flow on this domain. -/
theorem metricMatrix_parabolic_of_comparison [SigmaCompactSpace X] (hb : IsKahler b)
    {U : Set X} (hu : IsOpen U) (e : Chart n X) (L : EU ≃L[ℝ] V) (o : EU)
    {r R : ℝ} (hr : r < R) (hs : MapsTo L (Metric.closedBall o R) e.val.target)
    (hin : ∀ y ∈ Metric.closedBall o R, e.val.symm (L y) ∈ U)
    {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ → ℝ≥0, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ≥0,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      let G := fun p : ParabolicPoint EU ↦ metricMatrix (w p.time) e (L p.space)
      LipschitzOnWith C₀ G (parabolicCylinder {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ}
        (Metric.closedBall o r)) ∧
      ∀ ε : ℝ, 0 < ε → LipschitzOnWith (C ε) G
        (parabolicCylinder {t : ℝ | ε ≤ t ∧ ENNReal.ofReal t < τ} (Metric.closedBall o r)) := by
  let K := L '' Metric.closedBall o R
  have hk : IsCompact K := (isCompact_closedBall o R).image L.continuous
  have hs' : K ⊆ e.val.target := hs.image_subset
  have hin' : ∀ z ∈ K, e.val.symm z ∈ U := by rintro _ ⟨y,hy,rfl⟩; exact hin y hy
  obtain ⟨M,_,hM⟩ := exists_metric_inverse_bound hb e hk hs' hN
  obtain ⟨D,hD⟩ := chart_derivative_bound_of_comparison hb hu e hk hs' hin' hN
  choose F hF using exists_clock_on_interval hr e L o
    (hs.mono_left Metric.ball_subset_closedBall) M.toNNReal
  refine ⟨fun ε ↦ F (D ε),fun w₀ hw₀ ↦ ?_⟩
  obtain ⟨D₀,hD₀⟩ := hD w₀ hw₀
  refine ⟨F D₀,?_⟩
  intro τ w hw hc G
  have hbnd (t : ℝ) (ht : 0 ≤ t) (ht' : ENNReal.ofReal t < τ) (y : EU)
      (hy : y ∈ Metric.ball o R) :
      ‖metricMatrix (w t) e (L y)‖ ≤ M.toNNReal ∧ ‖(metricMatrix (w t) e (L y))⁻¹‖ ≤
        M.toNNReal := by
    have hy' := Metric.ball_subset_closedBall hy
    have h := hM (w t) (flow_slice hw ht ht') _ (mem_image_of_mem _ hy')
      (hc t ht ht' e _ (hs hy') (hin y hy'))
    exact ⟨h.1.trans (Real.le_coe_toNNReal M),h.2.trans (Real.le_coe_toNNReal M)⟩
  have hder := hD₀ τ w hw hc
  constructor
  · refine hF D₀ w₀ τ w hw _ (ordConnected_lifespan 0 τ) (fun _ h ↦ h)
      (fun t h ↦ hbnd t h.1 h.2) ?_
    intro t h y hy
    exact (hder t h.1 h.2 (L y) (mem_image_of_mem _ (Metric.ball_subset_closedBall hy))).1
  intro ε hε
  refine hF (D ε) w₀ τ w hw _ (ordConnected_lifespan ε τ)
    (fun _ h ↦ ⟨hε.le.trans h.1,h.2⟩) (fun t h ↦ hbnd t (hε.le.trans h.1) h.2) ?_
  intro t h y hy
  exact (hder t (hε.le.trans h.1) h.2 (L y)
    (mem_image_of_mem _ (Metric.ball_subset_closedBall hy))).2 ε hε h.1

end KAWA.OpenDomain
