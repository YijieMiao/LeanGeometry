module

public import ECalabi
public import YCompact
import LeanGeometry.Geometry.Kahler.ChartNorm
import all LeanGeometry.Geometry.Complex.FormJetCompactness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! # Compactness of the complex Laplacians on the elliptic path

The coordinate trace is a smooth function of the base point and the real
two-form in a finite-dimensional fiber. First derivative bounds on the
metric and pointwise comparison keep the derivative of this function
uniformly bounded on each compact subchart. The mean value inequality
then gives equicontinuity on the manifold.
-/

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

open scoped Matrix.Norms.Elementwise
local notation "Alt" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private def fiberMatrix (w : Alt) : Mat :=
  Matrix.of fun i j ↦
    ((w ![Pi.single i 1, Complex.I • Pi.single j 1] / 2 : ℝ) : ℂ) +
    ((w ![Pi.single i 1, Pi.single j 1] / 2 : ℝ) : ℂ) * Complex.I

private def traceInChart (p : ↥(closedForms n X)) (e : Chart n X) (z : V × Alt) : ℝ :=
  ((metricMatrix p e z.1)⁻¹ * fiberMatrix z.2).trace.re - n

private theorem fiber_smooth (i j : Fin n) :
    ContDiff ℝ ∞ (fun w : Alt ↦ fiberMatrix w i j) := by
  have h (v : V) : ContDiff ℝ ∞ (fun w : Alt ↦ ((w ![Pi.single i 1, v] / 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((ContinuousAlternatingMap.apply ℝ V ℝ ![Pi.single i 1, v]).contDiff.div_const 2)
  exact (h (Complex.I • Pi.single j 1)).add ((h (Pi.single j 1)).mul contDiff_const)

private theorem trace_smooth (hp : IsKahler p) (e : Chart n X) (z : V × Alt)
    (hz : z.1 ∈ e.val.target) : ContDiffAt ℝ ∞ (traceInChart p e) z := by
  have h : ContDiffAt ℝ ∞
      (fun w : V × Alt ↦ ((metricMatrix p e w.1)⁻¹ * fiberMatrix w.2).trace) z := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ?_
    exact ((metricMatrix_inv_smooth hp e hz i j).comp z contDiffAt_fst).mul
      ((fiber_smooth j i).contDiffAt.comp z contDiffAt_snd)
  exact (Complex.reCLM.contDiff.contDiffAt.comp z h).sub contDiffAt_const

private theorem trace_formula (hp : IsKahler p) (u : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    metricTrace hp (ddC n X u) (e.val.symm z) =
      traceInChart p e (z, (p + ddC n X u).val e z) := by
  have h := congrArg Complex.re (metricTrace_apply hp (p + ddC n X u) e hz)
  rw [Complex.ofReal_re, map_add] at h
  change (metricTrace hp p (e.val.symm z) + metricTrace hp (ddC n X u) (e.val.symm z)) = _ at h
  rw [metricTrace_self hp, add_comm] at h
  exact eq_sub_iff_add_eq.mpr h

private theorem trace_compact_bound (hp : IsKahler p) (e : Chart n X)
    {K : Set V} (hK : IsCompact K) (ht : K ⊆ e.val.target) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, ∀ w : Alt, ‖w‖ ≤ M →
      ‖fderiv ℝ (traceInChart p e) (z, w)‖ ≤ B := by
  let : FiniteDimensional ℝ Alt := form_finiteDimensional
  let : ProperSpace Alt := FiniteDimensional.proper ℝ _
  have hc : ContinuousOn (fderiv ℝ (traceInChart p e))
      (K ×ˢ Metric.closedBall (0 : Alt) M) :=
    fun z hz ↦ ((trace_smooth hp e z (ht hz.1)).continuousAt_fderiv
      (by simp)).continuousWithinAt
  obtain ⟨B, hB⟩ := (hK.prod (isCompact_closedBall (0 : Alt) M)).exists_bound_of_continuousOn hc
  refine ⟨|B|, abs_nonneg _, fun z hz w hw ↦ ?_⟩
  exact (hB (z,w) ⟨hz, by simpa only [Metric.mem_closedBall, dist_zero_right] using hw⟩).trans
    (le_abs_self B)

private theorem trace_derivative_le (hp : IsKahler p) (e : Chart n X) {z : V}
    (hz : z ∈ e.val.target) (u : FunR) {B C : ℝ} (hB : 0 ≤ B)
    (hb : ‖fderiv ℝ (traceInChart p e) (z, (p + ddC n X u).val e z)‖ ≤ B)
    (hc : ‖fderiv ℝ ((p + ddC n X u).val e) z‖ ≤ C) :
    ‖fderiv ℝ (metricTrace hp (ddC n X u) ∘ e.val.symm) z‖ ≤ B * max 1 C := by
  let q := p + ddC n X u
  let g := fun w ↦ (w, q.val e w)
  have he : metricTrace hp (ddC n X u) ∘ e.val.symm =ᶠ[𝓝 z] traceInChart p e ∘ g :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ trace_formula hp u e hy
  have hd := (q.property.2.1 e _ hz).1.differentiableAt (by simp)
  have hg : HasFDerivAt g ((ContinuousLinearMap.id ℝ V).prod (fderiv ℝ (q.val e) z)) z :=
    (hasFDerivAt_id _).prodMk hd.hasFDerivAt
  have ht := (trace_smooth hp e (g z) hz).differentiableAt (by simp)
  rw [he.fderiv_eq (𝕜 := ℝ), fderiv_comp _ ht hg.differentiableAt, hg.fderiv]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply mul_le_mul hb _ (norm_nonneg _) hB
  rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  exact max_le_max ContinuousLinearMap.norm_id_le hc

private theorem trace_derivative_bound [NeZero n] [ConnectedSpace X] (hp : IsKahler p)
    (F : FunR) (e : Chart n X) {K : Set V} (hK : IsCompact K) (ht : K ⊆ e.val.target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : ℝ, 0 < k →
      ∀ u : FunR, IsKahler (p + ddC n X u) →
      (∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (s * F x)) →
      ∀ z ∈ K, ‖fderiv ℝ (metricTrace hp (ddC n X u) ∘ e.val.symm) z‖ ≤ C := by
  obtain ⟨N, hN, htr⟩ := path_equivalence hp F
  obtain ⟨C, hC, hc⟩ := path_metric_first hp F e hK ht
  have hp' : ContinuousOn (p.val e) K :=
    fun z hz ↦ (p.property.2.1 e z (ht hz)).1.continuousAt.continuousWithinAt
  obtain ⟨M, hm⟩ := hK.exists_bound_of_continuousOn hp'
  obtain ⟨B, hB, hb⟩ := trace_compact_bound hp e hK ht (N * M)
  refine ⟨B * max 1 C, mul_nonneg hB (hC.le.trans (le_max_right _ _)), ?_⟩
  intro s hs k hk u hq he z hz
  have hcomp := (htr s hs k hk u _ hq rfl he).2 e z (ht hz)
  have hw := chartNorm_le_of_metric_upper (w₀ := p) hq e (ht hz) hN
    (fun v ↦ (hcomp v).1)
  have hbound := hw.trans (mul_le_mul_of_nonneg_left (hm z hz) hN.le)
  refine trace_derivative_le hp e (ht hz) u hB (hb z hz _ hbound) ?_
  simpa only [norm_iteratedFDeriv_one] using hc s hs k hk u _ hq rfl he z hz

omit [T2Space X] [CompactSpace X] in
private theorem equicontinuous_of_chart_bound (v : ℕ → FunR)
    (hb : ∀ (e : Chart n X) (K : Set V), IsCompact K → K ⊆ e.val.target →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ z ∈ K, ‖fderiv ℝ (v i ∘ e.val.symm) z‖ ≤ C) :
    Equicontinuous (fun i ↦ ⇑(v i)) := by
  intro x
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source V x
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (e.val.open_target.mem_nhds (e.val.map_source hx))
  obtain ⟨C, _, hC⟩ := hb e _ (isCompact_closedBall (e.val x) r) hsub
  have ht : Tendsto (fun y ↦ C * ‖e.val y - e.val x‖) (𝓝 x) (𝓝 0) := by
    simpa using (((e.val.continuousAt hx).tendsto.sub_const (e.val x)).norm.const_mul C)
  apply Metric.equicontinuousAt_iff_right.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε), e.val.open_source.mem_nhds hx,
    (e.val.continuousAt hx).tendsto.eventually (Metric.closedBall_mem_nhds _ hr)] with y hy hys hyb
  intro i
  have hh := (convex_closedBall (e.val x) r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (smooth_in_chart (v i) e (hsub hz)).differentiableAt (by simp)) (hC i)
    (Metric.mem_closedBall_self hr.le) hyb
  rw [Function.comp_apply, Function.comp_apply, e.val.left_inv hys, e.val.left_inv hx] at hh
  rw [dist_comm, dist_eq_norm]
  exact hh.trans_lt hy

/-- Along any sequence of smooth solutions the complex Laplacians admit
a uniformly convergent subsequence, and their first derivatives are
uniformly bounded on every compact subchart along the entire sequence.
No normalization of the potentials is required. -/
theorem path_trace_subsequence [NeZero n] [ConnectedSpace X] (hp : IsKahler p) (F : FunR)
    (s k : ℕ → ℝ) (u : ℕ → FunR) (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1)
    (hk : ∀ i, 0 < k i) (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = k i * Real.exp (s i * F x)) :
    (∃ (f : X → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoUniformly (fun i x ↦ metricTrace hp (ddC n X (u (φ i))) x) f atTop) ∧
    ∀ (e : Chart n X) (K : Set V), IsCompact K → K ⊆ e.val.target →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ z ∈ K,
        ‖fderiv ℝ (metricTrace hp (ddC n X (u i)) ∘ e.val.symm) z‖ ≤ C := by
  let v := fun i ↦ metricTrace hp (ddC n X (u i))
  have hb (e : Chart n X) (K : Set V) (hK : IsCompact K) (ht : K ⊆ e.val.target) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ z ∈ K, ‖fderiv ℝ (v i ∘ e.val.symm) z‖ ≤ C := by
    obtain ⟨C, hC, h⟩ := trace_derivative_bound hp F e hK ht
    exact ⟨C, hC, fun i ↦ h _ (hs i) _ (hk i) _ (hq i) (he i)⟩
  obtain ⟨B, hB, htr⟩ := path_equivalence hp F
  have hv (i : ℕ) (x : X) : |v i x| ≤ B + n := by
    have hi := ((htr _ (hs i) _ (hk i) _ _ (hq i) rfl (he i)).1 x).1
    have hl := metricTrace_nonneg hp (hq i) x
    have hsum : metricTrace hp (p + ddC n X (u i)) x = (n:ℝ) + v i x := by
      rw [map_add]
      exact congrArg (· + v i x) (metricTrace_self hp x)
    rw [hsum] at hi hl
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by linarith only [hl, hB], by linarith only [hi, hn]⟩
  obtain ⟨f, φ, _, hφ, ht⟩ := subseq_of_equicontinuous (fun i ↦ ⇑(v i))
    (fun i ↦ (v i).contMDiff.continuous) (equicontinuous_of_chart_bound v hb) (B + n) hv
  exact ⟨⟨f, φ, hφ, ht⟩, hb⟩

end KAWA.Elliptic
