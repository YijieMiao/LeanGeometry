module

public import LeanWorkspace.KAWA.TraceEvolution
import LeanWorkspace.KAWA.MetricOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# First derivatives of the metric in the proof of KAWA Theorem 3.11

This is the comparison of the two contractions in Sherman–Weinkove,
*Interior derivative estimates for the Kähler-Ricci flow*, §2, (2.1) and (2.7).
The mixed square in KAWA (3.23) controls the square of the difference of the
Chern connections, with a pointwise constant given by the reverse trace.
-/

public section
namespace KAWA
open Matrix Complex Set
open scoped ComplexOrder MatrixOrder Manifold ContDiff Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => (Fin n → ℂ)

/-- Comparison of the full metric contraction with the mixed contraction,
without a choice of normal coordinates or a simultaneous eigenbasis. -/
theorem traceTensorSquare_calabi_le {H G : Mat} (hH : H.PosDef) (hG : G.PosDef)
    (A : Fin n → Mat) :
    traceTensorSquare G G A ≤ (G⁻¹ * H).trace * traceTensorSquare H G A := by
  have hle := matrix_le_trace_mul hH.inv hG.inv.posSemidef
  rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),
    trace_mul_comm H G⁻¹, ← sub_nonneg] at hle
  obtain ⟨R,hR⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hle
  have h (k l : Fin n) :
      (1⁻¹ * ((A l * R)ᴴ * G⁻¹ * (A k * R))).trace =
        (G⁻¹ * H).trace * (H⁻¹ * ((A l)ᴴ * G⁻¹ * A k)).trace -
          (G⁻¹ * ((A l)ᴴ * G⁻¹ * A k)).trace := by
    rw [inv_one, one_mul, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Rᴴ,
      Matrix.mul_assoc Rᴴ, trace_mul_cycle Rᴴ, ← star_eq_conjTranspose,
      ← hR, Matrix.sub_mul, trace_sub, Matrix.smul_mul,
      trace_smul, smul_eq_mul]
  have hn := traceTensorSquare_nonneg (G₀ := 1) PosDef.one hG (fun k ↦ A k * R)
  rw [← sub_nonneg]
  simp only [traceTensorSquare, h, mul_sub, Finset.sum_sub_distrib] at hn
  simpa only [traceTensorSquare, Finset.mul_sum, mul_left_comm (G⁻¹ * H).trace] using hn

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {b g : ↥(closedForms n X)} {z : Fin n → ℂ}

/-- The chart expression for |∇ᵇg|² measured with g in all three slots.
Its use as a squared norm requires positive metrics on the chart. -/
@[expose] noncomputable def calabiEnergy (b g : ↥(closedForms n X)) (e : Chart n X) (z : V) : ℝ :=
  (traceTensorSquare (metricMatrix g e z) (metricMatrix g e z)
    (relativeMetricDerivative b g e z)).re

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]

theorem calabiEnergy_nonneg (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) :
    0 ≤ calabiEnergy b g e z :=
  (Complex.nonneg_iff.mp (traceTensorSquare_nonneg (metricMatrix_posDef hg e hz)
    (metricMatrix_posDef hg e hz) (relativeMetricDerivative b g e z))).1

/-- Equivalence with the square of the connection difference, contracted
with two copies of the inverse metric and one copy of the metric. -/
theorem calabiEnergy_connection (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) :
    let G := metricMatrix g e z
    let D := fun k ↦ chernSymbol g e z k - chernSymbol b e z k
    calabiEnergy b g e z =
      (∑ k, ∑ l, G⁻¹ k l * (G⁻¹ * ((D l)ᴴ * G * D k)).trace).re := by
  intro G D
  have hi := isUnit_iff_ne_zero.mpr (metricMatrix_posDef hg e hz).det_pos.ne'
  have he (k : Fin n) : relativeMetricDerivative b g e z k = G * D k := by
    unfold D G
    unfold relativeMetricDerivative chernSymbol
    rw [Matrix.mul_sub, Matrix.mul_nonsing_inv_cancel_left _ _ hi]
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [he, he, conjTranspose_mul, show Gᴴ = G from (metricMatrix_isHermitian g e hz).eq,
    Matrix.mul_nonsing_inv_cancel_right G _ hi, ← Matrix.mul_assoc (D l)ᴴ]

/-- The reverse relative trace bounds the loss in converting the mixed
square of (3.23) to the full Calabi energy. -/
theorem calabiEnergy_le_trace (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target) :
    calabiEnergy b g e z ≤ metricTrace hg b (e.val.symm z) *
      (traceTensorSquare (metricMatrix b e z) (metricMatrix g e z)
        (relativeMetricDerivative b g e z)).re := by
  have h := traceTensorSquare_calabi_le (metricMatrix_posDef hb e hz)
    (metricMatrix_posDef hg e hz) (relativeMetricDerivative b g e z)
  rw [← metricTrace_apply hg b e hz] at h
  have h' := (Complex.le_def.mp h).1
  rw [Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at h'
  exact h'

/-- A one-sided comparison of real forms controls the trace, with the
complex dimension as the factor. The smaller form may be indefinite. -/
theorem metricTrace_le_of_form_le (hb : IsKahler b) (e : Chart n X)
    (hz : z ∈ e.val.target) {N : ℝ}
    (h : ∀ v : V, g.val e z ![v, I • v] ≤ N * b.val e z ![v, I • v]) :
    metricTrace hb g (e.val.symm z) ≤ N * (n : ℝ) := by
  let a := N • b - g
  have hpos : (metricMatrix a e z).PosSemidef := by
    have hh := metricMatrix_isHermitian a e hz
    refine PosSemidef.of_dotProduct_mulVec_nonneg hh fun v ↦ ?_
    have h0 : 0 ≤ a.val e z ![v, I • v] := sub_nonneg.mpr (h v)
    rw [metricMatrix_eval a e hz, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      Complex.I_mul_im] at h0
    exact Complex.nonneg_iff.mpr ⟨nonneg_of_mul_nonneg_right h0 zero_lt_two,
      (Complex.conj_eq_iff_im.mp (star_hermitian_pairing hh v v)).symm⟩
  obtain ⟨R,_,hr⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp
    (metricMatrix_posDef hb e hz).inv.isStrictlyPositive
  have hn := (hpos.conjTranspose_mul_mul_same R).trace_nonneg
  rw [trace_mul_cycle, ← star_eq_conjTranspose, ← hr, ← metricTrace_apply hb a e hz] at hn
  have hr' : 0 ≤ metricTrace hb a (e.val.symm z) := (Complex.nonneg_iff.mp hn).1
  unfold a at hr'
  have hs := _root_.map_sub (metricTrace hb) (N • b) g
  rw [_root_.map_smul] at hs
  erw [hs] at hr'
  rw [← metricTrace_self hb (e.val.symm z)]
  exact sub_nonneg.mp hr'

/-- The negative square in (3.23) absorbs the full Calabi energy divided by
the reverse trace, including the right derivative at zero. -/
theorem trace_heat_calabi (hb : IsKahler b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ∃ (e : Chart n X) (z : V),
      z ∈ e.val.target ∧ e.val.symm z = x ∧
      ∀ (T : ℝ) (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow b w T),
        ∀ t (ht : t ∈ Ico 0 T),
          let hp := hw.2.2.choose t ht
          derivWithin (fun s ↦ metricTrace hb (w s) x) (Ico 0 T) t -
            complexLaplacian hp (metricTrace hb (w t)) x +
            calabiEnergy b (w t) e z / metricTrace hp b x ≤
              C * metricTrace hb (w t) x * metricTrace hp b x := by
  obtain ⟨C,hC,H⟩ := trace_heat hb
  refine ⟨C,hC,fun x ↦ ?_⟩
  obtain ⟨e,z,hz,rfl,h⟩ := H x
  refine ⟨e,z,hz,rfl,?_⟩
  intro T w hw t ht hp
  have he := calabiEnergy_le_trace hb hp e hz
  have hs := (Complex.nonneg_iff.mp (traceTensorSquare_nonneg (metricMatrix_posDef hb e hz)
    (metricMatrix_posDef hp e hz) (relativeMetricDerivative b (w t) e z))).1
  have hg := metricTrace_nonneg hp hb (e.val.symm z)
  rw [mul_comm] at he
  exact (add_le_add (h T w hw t ht) (div_le_of_le_mul₀ hg hs he)).trans_eq (sub_add_cancel _ _)

/-- Trace variation for a fixed reference independent of the initial datum. -/
private theorem trace_time_reference {w₀ : ↥(closedForms n X)} {T t : ℝ}
    {w : ℝ → ↥(closedForms n X)} (hw : IsKahlerRicciFlow w₀ w T) (hb : IsKahler b)
    (ht : t ∈ Ico 0 T) (hp : IsKahler (w t)) (e : Chart n X) (hz : z ∈ e.val.target) :
    derivWithin (fun s ↦ metricTrace hb (w s) (e.val.symm z)) (Ico 0 T) t =
      -metricTrace hb (ricciForm (w t) hp) (e.val.symm z) := by
  let L := Complex.reCLM.comp (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap
  let P := L.comp (LinearMap.mulLeft ℝ (metricMatrix b e z)⁻¹).toContinuousLinearMap
  have he (a : ↥(closedForms n X)) : metricTrace hb a (e.val.symm z) = P (metricMatrix a e z) := by
    have ht := congrArg Complex.re (metricTrace_apply hb a e hz)
    exact ht
  simp only [he]
  rw [← _root_.map_neg]
  exact (P.hasFDerivAt.comp_hasDerivWithinAt t
    (hw.hasDerivWithinAt_metricMatrix ht hp e hz)).derivWithin (uniqueDiffOn_Ico 0 T t ht)

/-- Under (3.27) at a point, the trace heat inequality absorbs a fixed
positive multiple of the full Calabi energy. The background b need not
equal the initial metric. The constants precede the time horizon, the
initial metric, and the particular solution. -/
theorem trace_heat_calabi_of_comparison (hb : IsKahler b) {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ∃ (e : Chart n X) (z : V),
      z ∈ e.val.target ∧ e.val.symm z = x ∧
      ∀ (w₀ : ↥(closedForms n X)) (T : ℝ) (w : ℝ → ↥(closedForms n X))
        (hw : IsKahlerRicciFlow w₀ w T) (t : ℝ) (ht : t ∈ Ico 0 T),
        (∀ v : V, N⁻¹ * b.val e z ![v, I • v] ≤ (w t).val e z ![v, I • v] ∧
          (w t).val e z ![v, I • v] ≤ N * b.val e z ![v, I • v]) →
        derivWithin (fun s ↦ metricTrace hb (w s) x) (Ico 0 T) t -
          complexLaplacian (hw.2.2.choose t ht) (metricTrace hb (w t)) x +
          calabiEnergy b (w t) e z / (N * (n : ℝ) + 1) ≤ C := by
  obtain ⟨C,hC,H⟩ := trace_laplacian_lower hb
  have hD : 0 ≤ N * (n : ℝ) := mul_nonneg hN.le (Nat.cast_nonneg _)
  refine ⟨C * (N * n) * (N * n), mul_nonneg (mul_nonneg hC hD) hD, fun x ↦ ?_⟩
  obtain ⟨e,z,hz,rfl,h⟩ := H x
  refine ⟨e,z,hz,rfl,?_⟩
  intro w₀ T w hw t ht hbound
  have hp := hw.2.2.choose t ht
  have hf := metricTrace_le_of_form_le hb e hz (fun v ↦ (hbound v).2)
  have hr := metricTrace_le_of_form_le hp e hz
    (fun v ↦ (inv_mul_le_iff₀ hN).mp (hbound v).1)
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hf hC) hr
    (metricTrace_nonneg hp hb _) (mul_nonneg hC hD)
  have hs := (Complex.nonneg_iff.mp (traceTensorSquare_nonneg (metricMatrix_posDef hb e hz)
    (metricMatrix_posDef hp e hz) (relativeMetricDerivative b (w t) e z))).1
  have he := (calabiEnergy_le_trace hb hp e hz).trans
    (mul_le_mul_of_nonneg_right (hr.trans (le_add_of_nonneg_right zero_le_one)) hs)
  rw [mul_comm] at he
  have hdiv := div_le_of_le_mul₀ (add_nonneg hD zero_le_one) hs he
  rw [trace_time_reference hw hb ht hp e hz]
  linarith only [h _ hp, hprod, hdiv]

/-- The antiholomorphic derivative of the Chern connection difference
is the curvature difference with the opposite sign. The reference
curvature term is kept, so the background may be curved. -/
theorem calabi_connection_curvature (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) (k l : Fin n) :
    wirtingerBar (fun y ↦ chernSymbol g e y k - chernSymbol b e y k) z (Pi.single l 1) =
      chernCurvature b e z k l - chernCurvature g e z k l := by
  unfold chernCurvature wirtingerBar
  erw [fderiv_fun_sub (chernSymbol_differentiableAt hg e hz k)
    (chernSymbol_differentiableAt hb e hz k)]
  simp only [_root_.sub_apply, smul_add, smul_sub]
  abel

/-- Recover the metric evolution from the contraction of the spatial
derivative of the connection difference, in every chart. -/
theorem IsKahlerRicciFlow.hasDerivWithinAt_metricMatrix_calabi
    {w₀ : ↥(closedForms n X)} {T t : ℝ} {w : ℝ → ↥(closedForms n X)}
    (hw : IsKahlerRicciFlow w₀ w T) (hb : IsKahler b) (ht : t ∈ Ico 0 T)
    (e : Chart n X) (hz : z ∈ e.val.target) :
    let G := metricMatrix (w t) e z
    HasDerivWithinAt (fun s ↦ metricMatrix (w s) e z)
      (G * ∑ k, ∑ l, G⁻¹ k l •
        (wirtingerBar (fun y ↦ chernSymbol (w t) e y k - chernSymbol b e y k) z (Pi.single l 1) -
          chernCurvature b e z k l)) (Ico 0 T) t := by
  intro G
  have hp := hw.2.2.choose t ht
  have h := hw.hasDerivWithinAt_metricMatrix ht hp e hz
  rw [← ricciForm_matrix_contracted hp e hz] at h
  simp only [G, calabi_connection_curvature hb hp e hz, sub_right_comm _ _ (chernCurvature b e z _ _),
    sub_self, zero_sub, smul_neg, Finset.sum_neg_distrib, Matrix.mul_neg, Matrix.mul_sum,
    Matrix.mul_smul]
  exact h

end KAWA
