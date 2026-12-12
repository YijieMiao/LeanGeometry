module

public import LeanWorkspace.KAWA.LoweredCurvature
public import LeanWorkspace.KAWA.MetricOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Uniform control of the background curvature in the trace evolution, §3.4

The chart is chosen independently of the comparison metric. No normal
coordinates, positive lower bound on the dimension, or flow are needed.
-/

public section
namespace KAWA
open Matrix Filter
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

section Matrices

variable {A G H : Matrix (Fin n) (Fin n) ℂ}

/-- The Gram factorization controls arbitrary entries by the trace,
including off-diagonal entries. -/
private theorem norm_entry_le_trace (hA : A.PosSemidef) (i j : Fin n) :
    ‖A i j‖ ≤ A.trace.re := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp
    (Matrix.nonneg_iff_posSemidef.mpr hA)
  have he (p q : Fin n) : A p q = ∑ k, R p k * star (R q k) := by
    rw [hR, star_eq_conjTranspose, Matrix.mul_apply]
    rfl
  have hd (p : Fin n) : ∑ k, ‖R p k‖ ^ 2 ≤ A.trace.re := by
    have h : A p p ≤ A.trace :=
      Finset.single_le_sum (f := fun k ↦ A k k)
        (fun k _ ↦ hA.diag_nonneg) (Finset.mem_univ p)
    have h' := (Complex.le_def.mp h).1
    simpa only [he p p, Complex.re_sum, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq] using h'
  rw [he i j]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k, (‖R i k‖ ^ 2 + ‖R j k‖ ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul, norm_star]
      linarith only [sq_nonneg (‖R i k‖ - ‖R j k‖)]
    _ ≤ _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      linarith only [hd i, hd j]

private theorem trace_mul_nonneg (hH : H.PosDef) (hA : A.PosSemidef) :
    0 ≤ (H * A).trace := by
  obtain ⟨R, _, he⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp
    hH.isStrictlyPositive
  have h := (hA.conjTranspose_mul_mul_same R).trace_nonneg
  rwa [trace_mul_cycle, ← star_eq_conjTranspose, ← he] at h

private theorem entry_relative_bound (hH : H.PosDef) (hA : A.PosSemidef) (i j : Fin n) :
    ‖A i j‖ ≤ (H * A).trace.re * (H⁻¹).trace.re := by
  have ht := matrix_le_trace_mul hH.inv hA
  rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),
    ← sub_nonneg, Matrix.nonneg_iff_posSemidef] at ht
  have h := ht.trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_nonneg] at h
  have h' := (Complex.le_def.mp h).1
  rw [Complex.mul_re, ← (Complex.nonneg_iff.mp (trace_mul_nonneg hH hA)).2,
    zero_mul, sub_zero] at h'
  exact (norm_entry_le_trace hA i j).trans h'

private theorem curvature_sum_abs {a b : ℝ} (ha : ∀ i j, ‖A i j‖ ≤ a)
    (hb : ∀ i j, ‖G i j‖ ≤ b) (R : Fin n → Fin n → Mat) :
    ‖∑ k, ∑ l, G k l * (A * R k l).trace‖ ≤
      (∑ k, ∑ l, ∑ i, ∑ j, ‖R k l j i‖) * (a * b) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_mul, mul_comm ‖A i j‖, mul_left_comm, mul_comm ‖G k l‖]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (ha i j) (hb k l) (norm_nonneg _) ((norm_nonneg _).trans (ha i j))) (norm_nonneg _)

private noncomputable def curvatureCoefficient (H : Mat) (R : Fin n → Fin n → Mat) : ℝ :=
  (∑ k, ∑ l, ∑ i, ∑ j, ‖R k l j i‖) * (H⁻¹).trace.re ^ 2

private theorem curvature_contraction_bound (hH : H.PosDef) (hG : G.PosDef)
    (R : Fin n → Fin n → Mat) {C : ℝ} (hC : curvatureCoefficient H R ≤ C) :
    -C * (H⁻¹ * G).trace.re * (G⁻¹ * H).trace.re ≤
      (∑ k, ∑ l, G⁻¹ k l * (H⁻¹ * G * H⁻¹ * R k l).trace).re := by
  have ha : (H⁻¹ * G * H⁻¹).PosSemidef := by
    simpa only [hH.inv.isHermitian.eq] using hG.posSemidef.mul_mul_conjTranspose_same H⁻¹
  have h₁ (i j : Fin n) := entry_relative_bound hH ha i j
  have h₂ (i j : Fin n) := entry_relative_bound hH hG.inv.posSemidef i j
  rw [Matrix.mul_assoc H⁻¹ G H⁻¹,
    Matrix.mul_nonsing_inv_cancel_left H _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),
    trace_mul_comm G H⁻¹] at h₁
  rw [← Matrix.mul_assoc H⁻¹ G H⁻¹] at h₁
  rw [trace_mul_comm H G⁻¹] at h₂
  have hsum := curvature_sum_abs h₁ h₂ R
  have hS := (Complex.nonneg_iff.mp (trace_mul_nonneg hH.inv hG.posSemidef)).1
  have hT := (Complex.nonneg_iff.mp (trace_mul_nonneg hG.inv hH.posSemidef)).1
  rw [neg_mul, neg_mul, neg_le]
  refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hsum.trans ?_))
  refine le_trans (b := curvatureCoefficient H R * (H⁻¹ * G).trace.re * (G⁻¹ * H).trace.re) ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hS) hT)
  unfold curvatureCoefficient
  exact le_of_eq (by ring)

end Matrices

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ : ↥(closedForms n X)}

private theorem contDiffAt_wirtinger_entry {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ ∞ f z) (v : V) :
    ContDiffAt ℝ ∞ (fun y ↦ wirtinger f y v) z := by
  have hd := hf.fderiv_right (m := ∞) (by simp)
  exact ((hd.clm_apply (contDiffAt_const (c := v))).sub
    ((hd.clm_apply (contDiffAt_const (c := Complex.I • v))).const_smul Complex.I)).const_smul
      (2 : ℂ)⁻¹

private theorem contDiffAt_wirtingerBar_entry {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ ∞ f z) (v : V) :
    ContDiffAt ℝ ∞ (fun y ↦ wirtingerBar f y v) z := by
  have hd := hf.fderiv_right (m := ∞) (by simp)
  exact ((hd.clm_apply (contDiffAt_const (c := v))).add
    ((hd.clm_apply (contDiffAt_const (c := Complex.I • v))).const_smul Complex.I)).const_smul
      (2 : ℂ)⁻¹

/-- The four-index curvature coefficients vary smoothly within every chart. -/
theorem loweredCurvature_entry_smooth (h₀ : IsKahler w₀) (e : Chart n X)
    {z : Fin n → ℂ} (hz : z ∈ e.val.target) (k l j i : Fin n) :
    ContDiffAt ℝ ∞ (fun y ↦ loweredCurvature w₀ e y k l j i) z := by
  have he := (e.val.open_target.eventually_mem hz).mono fun y hy ↦
    loweredCurvature_formula h₀ e hy i j k l
  apply ContDiffAt.congr_of_eventuallyEq _ he
  refine (contDiffAt_wirtinger_entry
    (contDiffAt_wirtingerBar_entry (metricMatrix_entry_smooth w₀ e hz j i) _) _).neg.add ?_
  exact ContDiffAt.sum fun p _ ↦ ContDiffAt.sum fun q _ ↦
    ((metricMatrix_inv_smooth h₀ e hz p q).mul
      (contDiffAt_wirtinger_entry (metricMatrix_entry_smooth w₀ e hz q i) _)).mul
      (contDiffAt_wirtingerBar_entry (metricMatrix_entry_smooth w₀ e hz j p) _)

private theorem continuousAt_curvatureCoefficient (h₀ : IsKahler w₀) (e : Chart n X)
    {z : Fin n → ℂ} (hz : z ∈ e.val.target) :
    ContinuousAt (fun y ↦ curvatureCoefficient (metricMatrix w₀ e y)
      (loweredCurvature w₀ e y)) z := by
  have hI : ContDiffAt ℝ ∞ (fun y ↦ ((metricMatrix w₀ e y)⁻¹).trace) z :=
    ContDiffAt.sum fun i _ ↦ metricMatrix_inv_smooth h₀ e hz i i
  have hR : ContinuousAt (fun y ↦ ∑ k, ∑ l, ∑ i, ∑ j, ‖loweredCurvature w₀ e y k l j i‖) z :=
    tendsto_finsetSum _ fun k _ ↦ tendsto_finsetSum _ fun l _ ↦
      tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
        (loweredCurvature_entry_smooth h₀ e hz k l j i).continuousAt.norm
  exact hR.fun_mul ((Complex.continuous_re.continuousAt.comp hI.continuousAt).pow 2)

private theorem local_curvature_bound (h₀ : IsKahler w₀) (x : X) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝 x, ∃ (e : Chart n X) (z : Fin n → ℂ), z ∈ e.val.target ∧
      e.val.symm z = y ∧ curvatureCoefficient (metricMatrix w₀ e z) (loweredCurvature w₀ e z) ≤ B := by
  let e : Chart n X := ⟨chartAt (Fin n → ℂ) x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  let c := fun y ↦ curvatureCoefficient (metricMatrix w₀ e (e.val y))
    (loweredCurvature w₀ e (e.val y))
  have hc : ContinuousAt c x := (continuousAt_curvatureCoefficient h₀ e (e.val.map_source hx)).comp
    (e.val.continuousAt hx)
  refine ⟨c x + 1, ?_⟩
  have hlt : ∀ᶠ y in 𝓝 x, c y < c x + 1 :=
    hc.eventually_lt continuousAt_const (lt_add_one (c x))
  filter_upwards [e.val.open_source.eventually_mem hx, hlt] with y hy hcy
  exact ⟨e, e.val y, e.val.map_source hy, e.val.left_inv hy, hcy.le⟩

/-- The fixed curvature term in Theorem 3.9. The constant precedes every
point, and the coordinate system at a point works for all comparison metrics. -/
theorem background_curvature_bound (h₀ : IsKahler w₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ∃ (e : Chart n X) (z : Fin n → ℂ),
      z ∈ e.val.target ∧ e.val.symm z = x ∧
      ∀ G : Matrix (Fin n) (Fin n) ℂ, G.PosDef →
        let H := metricMatrix w₀ e z;
        -C * (H⁻¹ * G).trace.re * (G⁻¹ * H).trace.re ≤
          (∑ k, ∑ l, G⁻¹ k l * (H⁻¹ * G * H⁻¹ * loweredCurvature w₀ e z k l).trace).re := by
  classical
  choose B hB using local_curvature_bound h₀
  let U := fun x ↦ { y : X | ∃ (e : Chart n X) (z : Fin n → ℂ), z ∈ e.val.target ∧
    e.val.symm z = y ∧ curvatureCoefficient (metricMatrix w₀ e z) (loweredCurvature w₀ e z) ≤ B x }
  obtain ⟨s, _, hs⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ ↦ hB x)
  obtain ⟨C, hC⟩ := (s.image B).exists_le
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x
  obtain ⟨y, hy, hu⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  obtain ⟨e, z, hz, he, h⟩ := hu
  refine ⟨e, z, hz, he, fun G hG ↦ ?_⟩
  exact curvature_contraction_bound (metricMatrix_posDef h₀ e hz) hG _
    (h.trans ((hC _ (Finset.mem_image_of_mem B hy)).trans (le_max_left _ _)))

end KAWA
