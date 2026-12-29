module

public import MetricEvolution
public import InteriorClock
public import LeanGeometry.KahlerRicciFlow.CalabiUniform
public import LeanGeometry.KahlerRicciFlow.ChartInverseBound
import all LeanGeometry.KahlerRicciFlow.FlowClass
import LeanGeometry.KahlerRicciFlow.ShiftJets
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-!
# A parabolic modulus for the metric under two-sided comparison

A step towards Tosatti, KAWA, Theorem 3.11, p. 23. Starting from the
local spatial first derivative estimate and the component evolution, we
obtain a time modulus uniform in the lifespan. The delayed constant
precedes the initial metric. The application here still uses the
global-flow interface.
-/

public section
noncomputable section
namespace KAWA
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
local notation "Alt" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "d(" i ")" => (Pi.single (i : Fin n) (1 : ℂ))

private abbrev CoeffMap (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := E →L[ℝ] F

private def formMatrixMap : CoeffMap Alt Mat :=
  {
    toFun := fun g ↦ Matrix.of fun i j ↦
      ((g ![d(i), I • d(j)] / 2 : ℝ) : ℂ) + ((g ![d(i), d(j)] / 2 : ℝ) : ℂ) * I
    map_add' := by
      intro a b
      ext i j
      simp only [Matrix.of_apply, ContinuousAlternatingMap.add_apply, Matrix.add_apply,
        Complex.ofReal_div, Complex.ofReal_add]
      ring
    map_smul' := by
      intro r a
      ext i j
      simp only [Matrix.of_apply, ContinuousAlternatingMap.smul_apply, Matrix.smul_apply,
        Complex.real_smul, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_mul, RingHom.id_apply]
      ring
    cont := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      exact (Complex.continuous_ofReal.comp
        ((ContinuousAlternatingMap.apply ℝ V ℝ ![d(i), I • d(j)]).continuous.div_const 2)).add
        ((Complex.continuous_ofReal.comp
          ((ContinuousAlternatingMap.apply ℝ V ℝ ![d(i), d(j)]).continuous.div_const 2)).mul
          continuous_const) }

private theorem source_bound (C : ℝ≥0) :
    ∃ B : ℝ≥0, ∀ (G : Mat) (D : CoeffMap V Mat),
      ‖G⁻¹‖ ≤ C → ‖D‖ ≤ C → ‖metricHeatSource G D‖ ≤ B := by
  let P := fun q : Mat × (CoeffMap V Mat) ↦ -∑ k, ∑ l, q.1 k l •
    (((2 : ℂ)⁻¹ • (q.2 d(l) + I • q.2 (I • d(l)))) *
      (q.1 * ((2 : ℂ)⁻¹ • (q.2 d(k) - I • q.2 (I • d(k))))))
  have hc : Continuous P := by unfold P; fun_prop
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Mat × (CoeffMap V Mat)) (C : ℝ)).exists_bound_of_continuousOn
    (f := P) hc.continuousOn
  refine ⟨B.toNNReal, fun G D hG hD ↦ ?_⟩
  apply le_trans _ (Real.le_coe_toNNReal B)
  apply hB (G⁻¹,D)
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le hG hD

private theorem diagonal_bound (L : EU ≃L[ℝ] V) (C : ℝ≥0) :
    ∃ A : ℝ≥0, ∀ (G : Mat), ‖G⁻¹‖ ≤ C → ∀ i, complexHeatMatrix L G i i ≤ A := by
  let P := fun q : Mat ↦ fun i ↦
    (q * leviMatrix (((EuclideanSpace.proj i).comp L.symm.toContinuousLinearMap).smulRight
      ((EuclideanSpace.proj i).comp L.symm.toContinuousLinearMap))).trace.re
  have hc : Continuous P := by
    apply continuous_pi
    intro i
    exact Complex.continuous_re.comp (continuous_id.mul continuous_const).matrix_trace
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : Mat) (C : ℝ)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨A.toNNReal, fun G hG i ↦ ?_⟩
  have hm : G⁻¹ ∈ Metric.closedBall (0 : Mat) (C : ℝ) := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  exact (le_abs_self _).trans ((norm_le_pi_norm (P G⁻¹) i).trans
    ((hA G⁻¹ hm).trans (Real.le_coe_toNNReal A)))

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

private theorem form_derivative_le (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    ‖(show CoeffMap V Mat from fderiv ℝ (metricMatrix w e) z)‖ ≤ ‖formMatrixMap (n := n)‖ *
      ‖iteratedFDeriv ℝ 1 (w.val e) z‖ := by
  have hd := (w.property.2.1 e z hz).1.differentiableAt (by simp)
  let F := formMatrixMap (n := n)
  have he : metricMatrix w e = F ∘ w.val e := rfl
  rw [he, norm_iteratedFDeriv_one, (F.hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
  exact ContinuousLinearMap.opNorm_comp_le _ _

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {τ : ℝ≥0∞}
  [DecidableEq ι]

private theorem flow_slice {z : ℝ} (hw : IsKahlerRicciFlowOn w₀ w τ) (hz : 0 ≤ z)
    (hz' : ENNReal.ofReal z < τ) : IsKahler (w z) := by
  obtain ⟨T,hzT,hT⟩ := IsKahlerRicciFlowOn.finite_interval hz hz'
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
  obtain ⟨T,htT,hT⟩ := IsKahlerRicciFlowOn.finite_interval (ht t h).1 (ht t h).2
  have hw' := hw T ((ht t h).1.trans_lt htT.2) hT
  apply (hw'.hasDerivWithinAt_metricMatrix_heat htT e L (hs hx)).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htT.2)]
    with z hz hz' using ⟨(ht z hz).1, hz'⟩

private theorem ordConnected_lifespan (a : ℝ) (τ : ℝ≥0∞) :
    OrdConnected {t : ℝ | a ≤ t ∧ ENNReal.ofReal t < τ} :=
  ⟨fun _ hx _ hy _ hz ↦ ⟨le_trans hx.1 hz.1, (ENNReal.ofReal_mono hz.2).trans_lt hy.2⟩⟩

/-- Uniform parabolic Lipschitz control of all metric entries in the real
coordinates `L`. The interval is the entire half-open lifespan, allowed
to be infinite. Both estimates follow from comparison on the open set
alone for a globally defined flow. -/
theorem metricMatrix_parabolic_of_comparison (hb : IsKahler b)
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

end KAWA
