module

public import LeanWorkspace.KAWA.ExactForms
public import LeanWorkspace.KAWA.MetricTrace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanWorkspace.KAWA.FlowJets
import LeanWorkspace.KAWA.VolumeRicci
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FinCases

/-!
# Rigidity of the trace in the potential problem (KAWA, Lemma 2.1)

Compare two metrics directly, so that one only needs integration of
a single trace against the volume of the perturbed metric. The strict
integral inequality holds for every finite measure positive on open sets.
The last result isolates the remaining Stokes input. It does not assume
existence of a potential or solve the scalar Poisson equation.
-/

public section
namespace KAWA
open Matrix MeasureTheory Filter
open scoped Manifold ContDiff ComplexOrder MatrixOrder Topology

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem trace_pair_strict {A B D : Mat} (hA : A.PosDef) (hB : B.PosDef)
    (hD : D.IsHermitian) :
    0 ≤ (A⁻¹ * (D * B⁻¹ * D)).trace ∧
    ((A⁻¹ * (D * B⁻¹ * D)).trace = 0 ↔ D = 0) := by
  obtain ⟨R, hR, hr⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp
    hA.inv.isStrictlyPositive
  obtain ⟨S, hS, hs⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp
    hB.inv.isStrictlyPositive
  let Y := Sᴴ * D * R
  have he : (Yᴴ * Y).trace = (A⁻¹ * (D * B⁻¹ * D)).trace := by
    rw [hr, hs, ← trace_mul_cycle (star R) (D * (S * star S) * D) R]
    simp only [Y, conjTranspose_mul, conjTranspose_conjTranspose, hD.eq,
      star_eq_conjTranspose, Matrix.mul_assoc]
  rw [← he, trace_conjTranspose_mul_self_eq_zero_iff]
  refine ⟨(posSemidef_conjTranspose_mul_self Y).trace_nonneg, ?_⟩
  constructor
  · intro h
    apply (show IsUnit Sᴴ from hS.star).mul_left_cancel
    apply hR.mul_right_cancel
    simpa only [mul_zero, zero_mul] using h
  · intro h
    simp [Y, h]

private theorem matrix_trace_difference {A B : Mat} (hA : A.PosDef) (hB : B.PosDef) :
    (B⁻¹ * (B - A)).trace ≤ (A⁻¹ * (B - A)).trace ∧
      ((B⁻¹ * (B - A)).trace = (A⁻¹ * (B - A)).trace ↔ B = A) := by
  have hi : A⁻¹ * (B - A) * B⁻¹ = A⁻¹ - B⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne'),
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), mul_one, one_mul]
  have h := trace_pair_strict hA hB (hB.isHermitian.sub hA.isHermitian)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hi, Matrix.sub_mul, trace_sub,
    sub_eq_zero, sub_eq_zero] at h
  exact ⟨sub_nonneg.mp h.1, eq_comm.trans h.2⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w b : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

private theorem coordinate_trace_difference (hw : IsKahler w) (hb : IsKahler b)
    (e : Chart n X) {z : Fin n → ℂ} (hz : z ∈ e.val.target) :
    metricTrace hb (b - w) (e.val.symm z) ≤ metricTrace hw (b - w) (e.val.symm z) ∧
      (metricTrace hb (b - w) (e.val.symm z) = metricTrace hw (b - w) (e.val.symm z) ↔
        metricMatrix b e z = metricMatrix w e z) := by
  have hm : metricMatrix (b - w) e z = metricMatrix b e z - metricMatrix w e z := by
    rw [eq_sub_iff_add_eq, ← metricMatrix_add, show b - w + w = b from sub_add_cancel b w]
  have h := matrix_trace_difference (metricMatrix_posDef hw e hz) (metricMatrix_posDef hb e hz)
  rw [← hm, ← metricTrace_apply hb _ e hz, ← metricTrace_apply hw _ e hz] at h
  exact ⟨(Complex.le_def.mp h.1).1, Complex.ofReal_inj.symm.trans h.2⟩

/-- The trace of the displacement decreases along the segment between two metrics. -/
theorem metricTrace_difference_le (hw : IsKahler w) (hb : IsKahler b) (x : X) :
    metricTrace hb (b - w) x ≤ metricTrace hw (b - w) x := by
  let e : Chart n X := ⟨chartAt (Fin n → ℂ) x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have h := (coordinate_trace_difference hw hb e (e.val.map_source hx)).1
  rwa [e.val.left_inv hx] at h

/-- Equality everywhere detects equality of the actual alternating forms. -/
theorem metricTrace_difference_eq_iff (hw : IsKahler w) (hb : IsKahler b) :
    metricTrace hb (b - w) = metricTrace hw (b - w) ↔ b = w := by
  constructor
  · intro h
    apply closedForm_ext
    intro e z hz
    have hm := (coordinate_trace_difference hw hb e hz).2.mp
      (congrArg (fun f : FunR ↦ f (e.val.symm z)) h)
    apply ContinuousAlternatingMap.ext
    intro p
    have hp : p = ![p 0, p 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hp, metricMatrix_eval b e hz, metricMatrix_eval w e hz, hm]
  · rintro rfl
    rfl

variable [MeasurableSpace X] [BorelSpace X]

/-- Every nonzero primitive real (1,1)-form has strictly negative total
trace for all sufficiently small positive variations in its own direction.
There is no dimension or connectedness restriction. -/
theorem primitive_negative_integral (hw : IsKahler w) (a : ↥(closedForms n X))
    (h : metricTrace hw a = 0) (ha : a ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ hp : IsKahler (w + t • a),
      ∀ μ : Measure X, IsFiniteMeasure μ → Measure.IsOpenPosMeasure μ →
        (∫ x, metricTrace hp a x ∂μ) < 0 := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (eventually_kahler_variation hw a)] with t ht hp
  change 0 < t at ht
  refine ⟨hp, ?_⟩
  intro μ hfin hfull
  have hsub : w + t • a - w = t • a := add_sub_cancel_left w (t • a)
  have hle (x : X) : metricTrace hp a x ≤ 0 := by
    have he := metricTrace_difference_le hw hp x
    rw [hsub, map_smul, map_smul, h, smul_zero] at he
    change t * metricTrace hp a x ≤ 0 at he
    exact nonpos_of_mul_nonpos_right he ht
  have hne : ∃ x, metricTrace hp a x ≠ 0 := by
    by_contra! he
    have hh : metricTrace hp a = 0 := ContMDiffMap.ext he
    have heq : w + t • a = w := (metricTrace_difference_eq_iff hw hp).mp (by
      rw [hsub, map_smul, map_smul, hh, h])
    exact (smul_ne_zero ht.ne' ha) (add_left_cancel (heq.trans (add_zero w).symm))
  obtain ⟨x, hx⟩ := hne
  have hc : Continuous (fun y ↦ -metricTrace hp a y) := (metricTrace hp a).contMDiff.continuous.neg
  have hi := integral_pos_of_integrable_nonneg_ne_zero (μ := μ) hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun y ↦ neg_nonneg.mpr (hle y)) (neg_ne_zero.mpr hx)
  rwa [integral_neg, neg_pos] at hi

/-- Once Stokes is available for traces of exact forms, solving the scalar
equation already solves the full tensor equation, for the same function. -/
theorem poisson_iff_ddC_of_stokes (hw : IsKahler w)
    (hStokes : ∀ (b : ↥(closedForms n X)) (hb : IsKahler b),
      ∃ μ : Measure X, IsFiniteMeasure μ ∧ Measure.IsOpenPosMeasure μ ∧
        ∀ a : ↥(closedForms n X), IsExactForm a → (∫ x, metricTrace hb a x ∂μ) = 0)
    (a : ↥(closedForms n X)) (ha : IsExactForm a) (u : FunR) :
    complexLaplacian hw u = metricTrace hw a ↔ ddC n X u = a := by
  rw [complexLaplacian_eq_trace]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg (metricTrace hw) h⟩
  by_contra hn
  obtain ⟨t, hp, hneg⟩ := (primitive_negative_integral hw (ddC n X u - a)
    ((map_sub (metricTrace hw) (ddC n X u) a).trans (sub_eq_zero.mpr h)) (sub_ne_zero.mpr hn)).exists
  obtain ⟨μ, hf, ho, hs⟩ := hStokes _ hp
  exact (hneg μ hf ho).ne (hs _ ((isExactForm_ddC u).sub ha))

end KAWA
