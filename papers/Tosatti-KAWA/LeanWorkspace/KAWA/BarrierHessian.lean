module

public import LeanWorkspace.KAWA.FlowJets
public import LeanWorkspace.KAWA.MetricTracePositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # KAWA (4.4) and the local minimum in Lemma 4.10

The barrier is used only on its regular locus. The valid affine lower
bound retains the coefficient ε even at times beyond T.
-/
public section
namespace KAWA
open Matrix Filter Set
open scoped Manifold ContDiff ComplexOrder MatrixOrder Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ χ b : ↥(closedForms n X)} {ψ : X → ℝ} {U : Set X} {T S ε : ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- The middle inequality of (4.4) can fail on every right neighborhood.
This is a counterexample to that matrix inference with zero barrier Hessian. -/
theorem printed_barrier_matrix_counterexample :
    let H := (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let A := ((1 : ℝ) / 2) • H
    let T : ℝ := 1
    let ε : ℝ := 1 / 2
    H.PosDef ∧ A.PosDef ∧ 0 < T ∧ 0 < ε ∧ ε • H ≤ A + 0 ∧
      ∀ δ : ℝ, 0 < δ → ∃ s ∈ Icc (T - δ) (T + δ),
        ¬ (((T - s) / T) • (H - A) + (s / T * ε) • H ≤
          ((T - s) / T) • (H + 0) + (s / T) • (A + 0)) := by
  intro H A T ε
  have he : 0 < ε := by norm_num [ε]
  have hh : H.PosDef := PosDef.one
  refine ⟨hh, hh.smul he, zero_lt_one, he, by rw [add_zero], ?_⟩
  intro δ hδ
  refine ⟨T + δ, ⟨by linarith, le_rfl⟩, ?_⟩
  intro h
  have hd := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).diag_nonneg (i := 0)
  have hr := (Complex.nonneg_iff.mp hd).1
  simp only [H, A, T, ε, Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.add_re,
    Complex.smul_re, Complex.one_re, Complex.zero_re, smul_eq_mul] at hr
  linarith only [hδ, hr]

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
/-- The correct affine lower bound at every S, without any sign restriction
on the coefficient of the initial form in the interpolation. -/
theorem barrier_hessian_corrected (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
      ε • metricMatrix w₀ e z ≤ metricMatrix (w₀ + T • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ (ψ ∘ e.val.symm)) z))
    (S : ℝ) (e : Chart n X) {z : Fin n → ℂ}
    (hz : z ∈ e.val.target) (hu : e.val.symm z ∈ U) :
    ε • metricMatrix w₀ e z + (S - T) • metricMatrix χ e z ≤
      metricMatrix (w₀ + S • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ (ψ ∘ e.val.symm)) z) := by
  have h := add_le_add_left (hbar e z hz hu) ((S - T) • metricMatrix χ e z)
  refine h.trans_eq ?_
  rw [metricMatrix_add, metricMatrix_smul, metricMatrix_add, metricMatrix_smul]
  module

/-- The final estimate in (4.4) holds throughout a closed two-sided interval.
The same radius works on the whole regular locus of the barrier. -/
theorem barrier_hessian_stable (h₀ : IsKahler w₀) (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
      ε • metricMatrix w₀ e z ≤ metricMatrix (w₀ + T • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ (ψ ∘ e.val.symm)) z)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S ∈ Icc (T - δ) (T + δ),
      ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
        (ε / 2) • metricMatrix w₀ e z ≤ metricMatrix (w₀ + S • χ) e z +
          leviMatrix (fderiv ℝ (fderiv ℝ (ψ ∘ e.val.symm)) z) := by
  have hv := eventually_kahler_variation (h₀.smul (half_pos hε)) χ
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro S hS e z hz hu
  have hs : S - T ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith only [hr, hS.1, hS.2]
  have hp := (metricMatrix_posDef (hball hs) e hz).posSemidef.nonneg
  rw [metricMatrix_add, metricMatrix_smul, metricMatrix_smul] at hp
  refine le_trans ?_ (barrier_hessian_corrected hbar S e hz hu)
  rw [← sub_nonneg]
  convert hp using 1
  module

private theorem leviMatrix_fderiv_sub {f g : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    leviMatrix (fderiv ℝ (fderiv ℝ (f - g)) z) =
      leviMatrix (fderiv ℝ (fderiv ℝ f) z) - leviMatrix (fderiv ℝ (fderiv ℝ g) z) := by
  have he : fderiv ℝ (f - g) =ᶠ[𝓝 z] fderiv ℝ f - fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y h₁ h₂
    exact fderiv_sub (h₁.differentiableAt two_ne_zero) (h₂.differentiableAt two_ne_zero)
  rw [he.fderiv_eq, fderiv_sub
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one]
  refine Matrix.ext fun i j ↦ ?_
  apply Complex.ext <;>
    simp only [leviMatrix, Matrix.of_apply, Matrix.sub_apply, leviValue,
      Complex.sub_re, Complex.sub_im, _root_.sub_apply] <;> ring

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem preferred_chart_C2 {f : X → ℝ} {x : X}
    (hf : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ f x) :
    ContDiffAt ℝ 2 (f ∘ (chartAt (Fin n → ℂ) x).symm) (chartAt (Fin n → ℂ) x x) := by
  have h := contMDiffAt_iff_source.mp (hf.of_le (m := 2) (by simp))
  rw [ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt] at h
  exact h

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem leviMatrix_le_at_min {x : X} {f g : X → ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ g x)
    (hm : IsLocalMin (fun y ↦ f y - g y) x) :
    let e := chartAt (Fin n → ℂ) x
    leviMatrix (fderiv ℝ (fderiv ℝ (g ∘ e.symm)) (e x)) ≤
      leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e x)) := by
  have hm' : IsLocalMax (fun y ↦ g y - f y) x := by
    simpa only [neg_sub] using hm.neg
  have h := chartHessian_nonpos (preferred_chart_C2 (hg.sub hf)) hm'
  apply sub_nonpos.mp
  rw [← leviMatrix_fderiv_sub (preferred_chart_C2 hg) (preferred_chart_C2 hf)]
  exact h

/-- At a local minimum the background plus the Levi matrix of F
dominates ε times the initial metric. Only the germ of ψ at x is used. -/
theorem barrier_trace_lower_at_min (hb : IsKahler b) {x : X} (hx : x ∈ U)
    (hψ : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ ψ x)
    (F : FunR) (hm : IsLocalMin (fun y ↦ F y - ψ y) x)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
      ε • metricMatrix w₀ e z ≤ metricMatrix (w₀ + S • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ (ψ ∘ e.val.symm)) z)) :
    ε * metricTrace hb w₀ x ≤ metricTrace hb (w₀ + S • χ) x + complexLaplacian hb F x := by
  let e : Chart n X := ⟨chartAt (Fin n → ℂ) x, chart_mem_atlas _ _⟩
  have he : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source he
  have hψF := leviMatrix_le_at_min (F.contMDiff x) hψ hm
  have h := (hbar e _ hz (by rwa [e.val.left_inv he])).trans
    (add_le_add_right hψF _)
  have ht := trace_inv_mul_nonpos (sub_nonpos.mpr h) (metricMatrix_posDef hb e hz)
  rw [Matrix.mul_sub, Matrix.trace_sub, sub_nonpos, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_add, Matrix.trace_add, ← metricTrace_apply hb w₀ e hz,
    ← metricTrace_apply hb (w₀ + S • χ) e hz,
    ← complexLaplacian_apply hb F e hz, e.val.left_inv he, Complex.real_smul] at ht
  have hr := (Complex.le_def.mp ht).1
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.add_re] using hr

/-- The nonnegative trace needed at the spatial minimum in Lemma 4.10. -/
theorem barrier_trace_at_min (hb : IsKahler b) {x : X} (hx : x ∈ U)
    (hψ : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ ψ x)
    (F : FunR) (hm : IsLocalMin (fun y ↦ F y - ψ y) x)
    (h₀ : IsKahler w₀) (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
      ε • metricMatrix w₀ e z ≤ metricMatrix (w₀ + S • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ (ψ ∘ e.val.symm)) z)) :
    0 ≤ metricTrace hb (w₀ + S • χ) x + complexLaplacian hb F x := by
  exact (mul_nonneg hε.le (metricTrace_nonneg hb h₀ x)).trans
    (barrier_trace_lower_at_min hb hx hψ F hm hbar)

end KAWA
