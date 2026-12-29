module

public import OpenEvolution
import all LeanGeometry.Geometry.Kahler.BackgroundCurvature
import all LeanGeometry.KahlerRicciFlow.CalabiCutoff
import all LeanGeometry.KahlerRicciFlow.CalabiLocal
import all LeanGeometry.KahlerRicciFlow.CalabiIntrinsic
import all LeanGeometry.KahlerRicciFlow.InitialJets
import all LeanGeometry.KahlerRicciFlow.FlowClass
import LeanGeometry.KahlerRicciFlow.ShiftJets
import LeanGeometry.Geometry.Kahler.MetricTracePositive
import LeanGeometry.Geometry.Kahler.MetricOrder
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace KAWA.OpenDomain
open Matrix Complex Set Filter
open scoped Manifold ContDiff ENNReal Topology ComplexOrder MatrixOrder Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
  {b g w₀ : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- Uniform trace bound for an arbitrary fixed form on a compact set.
The comparison need only hold at the point where the trace is taken. -/
theorem exists_trace_bound {L : Set X} (hL : IsCompact L) (hb : IsKahler b)
    (a : ↥(closedForms n X)) {N : ℝ} (hN : 0 < N) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : ↥(closedForms n X)) (hg : IsKahler g) (x : X), x ∈ L →
      (∀ e : Chart n X, x ∈ e.val.source → ∀ v : V,
        N⁻¹ * b.val e (e.val x) ![v,I • v] ≤ g.val e (e.val x) ![v,I • v] ∧
        g.val e (e.val x) ![v,I • v] ≤ N * b.val e (e.val x) ![v,I • v]) →
      |metricTrace hg a x| ≤ B := by
  classical
  obtain ⟨s,e,K,hK,hcov⟩ := exists_compact_chart_cover n X hL
  choose M hM hm using fun i ↦ exists_metric_inverse_bound hb (e i) (hK i).1 (hK i).2 hN
  let F := fun (i : X) (p : V × Mat) ↦ (p.2 * metricMatrix a (e i) p.1).trace.re
  have hF (i : X) : ContinuousOn (F i) (K i ×ˢ Metric.closedBall (0 : Mat) (M i)) := by
    have hc : ContinuousOn (metricMatrix a (e i)) (K i) :=
      fun z hz ↦ (metricMatrix_smooth a (e i) ((hK i).2 hz)).continuousAt.continuousWithinAt
    have ht : Continuous (fun A : Mat ↦ A.trace.re) :=
      Complex.continuous_re.comp (continuous_id (X := Mat)).matrix_trace
    exact ht.comp_continuousOn
      (continuousOn_snd.mul (hc.comp continuousOn_fst (fun _ hx ↦ hx.1)))
  choose A ha using fun i ↦
    ((hK i).1.prod (isCompact_closedBall (0 : Mat) (M i))).exists_bound_of_continuousOn (hF i)
  refine ⟨∑ i ∈ s, |A i|, Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _), ?_⟩
  intro g hg x hx hcomp
  obtain ⟨i,hi,hi',hz⟩ := hcov x hx
  have hm' := (hm i g hg _ (interior_subset hz) (hcomp _ hi')).2
  have H := ha i ((e i).val x,(metricMatrix g (e i) ((e i).val x))⁻¹)
    ⟨interior_subset hz, by simpa [Metric.mem_closedBall] using hm'⟩
  dsimp only [F] at H
  rw [← metricTrace_apply hg a _ ((e i).val.map_source hi'),
    (e i).val.left_inv hi', Complex.ofReal_re, Real.norm_eq_abs] at H
  exact H.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i ↦ |A i|) (fun _ _ ↦ abs_nonneg _) hi))

/-- The cutoff bounds only use metric comparison on its compact neighborhood. -/
theorem cutoff_control {L : Set X} (hL : IsCompact L) (hb : IsKahler b) (f : FunR)
    {N : ℝ} (hN : 0 < N) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : ↥(closedForms n X)) (hg : IsKahler g) (x : X), x ∈ L →
      (∀ e : Chart n X, x ∈ e.val.source → ∀ v : V,
        N⁻¹ * b.val e (e.val x) ![v,I • v] ≤ g.val e (e.val x) ![v,I • v] ∧
        g.val e (e.val x) ![v,I • v] ≤ N * b.val e (e.val x) ![v,I • v]) →
      f x ∈ Icc 0 1 →
      -B ≤ complexLaplacian hg f x ∧ gradientNormSq hg f x ≤ B := by
  obtain ⟨P,hP,hp⟩ := exists_trace_bound hL hb (ddC n X f) hN
  obtain ⟨Q,hQ,hq⟩ := exists_trace_bound hL hb (ddC n X (f * f)) hN
  refine ⟨P + Q, by positivity, ?_⟩
  intro g hg x hx hc hf
  have hu : -complexLaplacian hg f x ≤ P :=
    (neg_le_abs _).trans (hp g hg x hx hc)
  have hv : complexLaplacian hg (f * f) x ≤ Q :=
    (le_abs_self _).trans (hq g hg x hx hc)
  rw [complexLaplacian_mul_self] at hv
  have hf' := (mul_le_mul_of_nonneg_left hu hf.1).trans
    (mul_le_of_le_one_left hP hf.2)
  constructor <;> linarith only [hv,hf',hu,hP,hQ]

theorem intrinsic_cutoff [SigmaCompactSpace X] {U K : Set X} (hu : IsOpen U)
    (hk : IsCompact K) (hku : K ⊆ U) :
    ∃ (L : Set X) (f : FunR), IsCompact L ∧ L ⊆ U ∧ K ⊆ L ∧
      (∀ x, f x ∈ Icc 0 1) ∧ (∀ x ∉ interior L, f x = 0) ∧ (∀ x ∈ K, f x = 1) := by
  let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace V X
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hk hu hku
  have hd : Disjoint (interior L)ᶜ K :=
    disjoint_left.mpr fun _ hx hy ↦ hx (hKL hy)
  obtain ⟨f,hzero,hone,hf⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤)
    𝓘(ℝ, V) isOpen_interior.isClosed_compl hk.isClosed hd
  exact ⟨L,f,hL,hLU,hKL.trans interior_subset,hf,fun _ hx ↦ hzero hx,fun _ hx ↦ hone hx⟩

end KAWA.OpenDomain
