module

public import OpenMetricClock
import all OpenMetricClock
import all LeanGeometry.KahlerRicciFlow.CalabiDerivative
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring

/-!
# A compact family of principal matrices in an open Kähler domain

For the local estimates in Tosatti, KAWA, Theorem 3.11, p. 23, a fixed
two-sided comparison gives one compact set of positive definite
principal matrices. Both the inverse metric and the principal matrix are
parabolically Lipschitz on each smaller chart cylinder. The delayed
constant is fixed before the initial metric, independently of lifespan.
-/

public section
noncomputable section
namespace KAWA.OpenDomain
open Matrix Complex Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder

set_option maxHeartbeats 1200000

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => Matrix ι ι ℝ

private def principalLinear (L : EU ≃L[ℝ] V) : Mat →L[ℝ] M :=
  LinearMap.toContinuousLinearMap {
    toFun := fun H ↦ Matrix.of fun i j ↦
      (H * leviMatrix (((EuclideanSpace.proj i).comp L.symm.toContinuousLinearMap).smulRight
        ((EuclideanSpace.proj j).comp L.symm.toContinuousLinearMap))).trace.re
    map_add' := by
      intro H K
      ext i j
      simp only [Matrix.of_apply, Matrix.add_mul, trace_add, Complex.add_re, Matrix.add_apply]
    map_smul' := by
      intro r H
      ext i j
      simp only [Matrix.of_apply, Matrix.smul_mul, trace_smul, Complex.smul_re,
        Matrix.smul_apply, RingHom.id_apply] }

omit [Fintype ι] in
private theorem principalLinear_apply (L : EU ≃L[ℝ] V) (G : Mat) :
    principalLinear L G⁻¹ = complexHeatMatrix L G := rfl

/-- The family is compact even though the positive cone itself is open.
Track each matrix simultaneously with a bounded right inverse, so that
no singular positive semidefinite matrix can enter the compact set. -/
theorem exists_compact_principal [DecidableEq ι] (L : EU ≃L[ℝ] V) (B : ℝ) :
    ∃ K : Set M, IsCompact K ∧ (∀ A ∈ K, A.PosDef) ∧
      ∀ G : Mat, G.PosDef → ‖G‖ ≤ B → ‖G⁻¹‖ ≤ B → complexHeatMatrix L G ∈ K := by
  let S := Metric.closedBall (0 : Mat × Mat) B ∩
    {p : Mat × Mat | p.1.PosSemidef ∧ p.1 * p.2 = 1}
  have hp : IsClosed {A : Mat | A.PosSemidef} := isClosed_setOfPred_posSemidef
  have hc : IsClosed {p : Mat × Mat | p.1 * p.2 = 1} :=
    isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
  have hS : IsCompact S := (isCompact_closedBall (0 : Mat × Mat) B).inter_right
    ((hp.preimage continuous_fst).inter hc)
  refine ⟨(principalLinear L ∘ Prod.snd) '' S,
    hS.image ((principalLinear L).continuous.comp continuous_snd),?_,?_⟩
  · rintro _ ⟨⟨G,H⟩,⟨_,hp',hi⟩,rfl⟩
    have hu : IsUnit G := (Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_right_inverse hi)
    change (principalLinear L H).PosDef
    rw [← Matrix.inv_eq_right_inv (show G * H = 1 from hi), principalLinear_apply]
    exact complexHeatMatrix_posDef L (hp'.posDef_iff_isUnit.mpr hu)
  · intro G hG hB hB'
    refine ⟨(G,G⁻¹), ⟨?_,hG.posSemidef, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hG.det_pos.ne')⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le hB hB'

private theorem inv_dist {G H : Mat} (hG : G.PosDef) (hH : H.PosDef)
    {B : ℝ≥0} (h₁ : ‖G⁻¹‖ ≤ B) (h₂ : ‖H⁻¹‖ ≤ B) :
    dist G⁻¹ H⁻¹ ≤ (((n : ℝ) * B) ^ 2) * dist G H := by
  have he : G⁻¹ - H⁻¹ = G⁻¹ * ((H - G) * H⁻¹) := by
    rw [Matrix.sub_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),
      Matrix.mul_sub, Matrix.mul_one, Matrix.nonsing_inv_mul_cancel_left _
        _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne')]
  rw [dist_comm G H, dist_eq_norm, dist_eq_norm, he]
  calc
    _ ≤ n * (‖G⁻¹‖ * ‖(H-G) * H⁻¹‖) := KAWA.mul_bound _ _
    _ ≤ n * ((B : ℝ) * (n * (‖H-G‖ * ‖H⁻¹‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h₁ (KAWA.mul_bound _ _) (norm_nonneg _) B.coe_nonneg)
        (Nat.cast_nonneg n)
    _ ≤ n * ((B : ℝ) * (n * (‖H-G‖ * B))) := by gcongr
    _ = _ := by ring

private theorem inverse_and_principal (L : EU ≃L[ℝ] V) (B C : ℝ≥0) :
    ∃ D : ℝ≥0, ∀ (S : Set (ParabolicPoint EU)) (g : ParabolicPoint EU → Mat),
      (∀ p ∈ S, (g p).PosDef ∧ ‖(g p)⁻¹‖ ≤ B) → LipschitzOnWith C g S →
      LipschitzOnWith D (fun p ↦ (g p)⁻¹) S ∧
      LipschitzOnWith D (fun p ↦ complexHeatMatrix L (g p)) S := by
  obtain ⟨F,hF⟩ : ∃ F : ℝ≥0, LipschitzWith F (principalLinear L) :=
    ⟨_, (principalLinear L).lipschitzWith⟩
  let E := ((n : ℝ≥0) * B)^2 * C
  refine ⟨max E (F * E),?_⟩
  intro S g hg hc
  have hi : LipschitzOnWith E (fun p ↦ (g p)⁻¹) S := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun p hp q hq ↦ ?_
    apply (inv_dist (hg p hp).1 (hg q hq).1 (hg p hp).2 (hg q hq).2).trans
    simp only [E, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc.dist_le_mul p hp q hq) (sq_nonneg _)
  exact ⟨hi.weaken (le_max_left _ _), (hF.comp_lipschitzOnWith hi).weaken (le_max_right _ _)⟩

variable [DecidableEq ι] {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
  {b : ↥(closedForms n X)}

/-- A compact set of positive definite principal matrices and parabolic
Lipschitz bounds in the elementwise matrix norm. All choices are uniform
in the terminal time, including infinity. Both the compact set and the
positive-delay bounds are independent of the initial metric. -/
theorem principal_parabolic_of_comparison (hb : IsKahler b)
    {U : Set X} (hu : IsOpen U) (e : Chart n X) (L : EU ≃L[ℝ] V) (o : EU)
    {r R : ℝ} (hr : r < R) (hs : MapsTo L (Metric.closedBall o R) e.val.target)
    (hin : ∀ y ∈ Metric.closedBall o R, e.val.symm (L y) ∈ U)
    {N : ℝ} (hN : 0 < N) :
    ∃ K : Set M, IsCompact K ∧ (∀ A ∈ K, A.PosDef) ∧
      ∃ C : ℝ → ℝ≥0, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ≥0,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      let G := fun p : ParabolicPoint EU ↦ metricMatrix (w p.time) e (L p.space)
      let A := fun p ↦ complexHeatMatrix L (G p)
      let Q := fun ε : ℝ ↦ parabolicCylinder {t : ℝ | ε ≤ t ∧ ENNReal.ofReal t < τ}
        (Metric.closedBall o r)
      MapsTo A (Q 0) K ∧
      (LipschitzOnWith C₀ (fun p ↦ (G p)⁻¹) (Q 0) ∧ LipschitzOnWith C₀ A (Q 0)) ∧
      ∀ ε : ℝ, 0 < ε → LipschitzOnWith (C ε) (fun p ↦ (G p)⁻¹) (Q ε) ∧
        LipschitzOnWith (C ε) A (Q ε) := by
  let S := L '' Metric.closedBall o R
  have hc : IsCompact S := (isCompact_closedBall o R).image L.continuous
  obtain ⟨B,_,hB⟩ := exists_metric_inverse_bound hb e hc hs.image_subset hN
  obtain ⟨K,hK,hp,hmem⟩ := exists_compact_principal L B
  obtain ⟨D,hD⟩ := metricMatrix_parabolic_of_comparison hb hu e L o hr hs hin hN
  choose F hF using inverse_and_principal L B.toNNReal
  refine ⟨K,hK,hp,fun ε ↦ F (D ε),?_⟩
  intro w₀ hw₀
  obtain ⟨D₀,hD₀⟩ := hD w₀ hw₀
  refine ⟨F D₀,?_⟩
  intro τ w hw hcomp G A Q
  have hG (p : ParabolicPoint EU) (h : p ∈ Q 0) :
      (G p).PosDef ∧ ‖G p‖ ≤ B ∧ ‖(G p)⁻¹‖ ≤ B := by
    have hy : p.space ∈ Metric.closedBall o R := Metric.closedBall_subset_closedBall hr.le h.2
    have hm := flow_slice hw h.1.1 h.1.2
    exact ⟨metricMatrix_posDef hm e (hs hy), hB _ hm _ (mem_image_of_mem _ hy)
      (hcomp _ h.1.1 h.1.2 e _ (hs hy) (hin _ hy))⟩
  have hi (p : ParabolicPoint EU) (h : p ∈ Q 0) :
      (G p).PosDef ∧ ‖(G p)⁻¹‖ ≤ B.toNNReal :=
    ⟨(hG p h).1,(hG p h).2.2.trans (Real.le_coe_toNNReal B)⟩
  have hder := hD₀ τ w hw hcomp
  refine ⟨fun p h ↦ hmem (G p) (hG p h).1 (hG p h).2.1 (hG p h).2.2,
    hF D₀ (Q 0) G hi hder.1,?_⟩
  intro ε hε
  exact hF (D ε) (Q ε) G
    (fun p h ↦ hi p ⟨⟨hε.le.trans h.1.1,h.1.2⟩,h.2⟩) (hder.2 ε hε)

open KAWA.Cutoff

omit [DecidableEq ι] in
/-- The freezing hypotheses on every translated parabolic cylinder.
This includes the centre value, positivity, and the same Lipschitz
constant for every matrix entry. Translation is an exact isometry in
the parabolic distance. -/
theorem principal_on_shifted_cylinder (A : ParabolicPoint EU → M) {K : Set M}
    (hK : ∀ a ∈ K, a.PosDef) {o x : EU} {r ε s : ℝ} {τ : ℝ≥0∞} {R T D : ℝ≥0}
    (hA : MapsTo A (parabolicCylinder {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ}
      (Metric.closedBall o r)) K)
    (hl : LipschitzOnWith D A (parabolicCylinder {t : ℝ | ε ≤ t ∧ ENNReal.ofReal t < τ}
      (Metric.closedBall o r)))
    (hε : 0 ≤ ε) (hs : ε ≤ s) (ht : ENNReal.ofReal (s + T) < τ)
    (hx : Metric.closedBall x (R : ℝ) ⊆ Metric.closedBall o r) :
    let a := fun t y ↦ A (parabolicPoint (s + t) y)
    a 0 x ∈ K ∧ (∀ p ∈ cylinder x R T, (a p.time p.space).PosDef) ∧
      ∀ i j, LipschitzOnWith D (fun p : ParabolicPoint EU ↦ a p.time p.space i j)
        (cylinder x R T) := by
  intro a
  let P := fun p : ParabolicPoint EU ↦ parabolicPoint (s + p.time) p.space
  have hp (p : ParabolicPoint EU) (h : p ∈ cylinder x R T) :
      P p ∈ parabolicCylinder {t : ℝ | ε ≤ t ∧ ENNReal.ofReal t < τ}
        (Metric.closedBall o r) :=
    ⟨⟨hs.trans (le_add_of_nonneg_right h.1.1),
      (ENNReal.ofReal_mono (add_le_add_right h.1.2 s)).trans_lt ht⟩, hx h.2⟩
  have hm (p : ParabolicPoint EU) (h : p ∈ cylinder x R T) : A (P p) ∈ K := by
    have h' := hp p h
    exact hA ⟨⟨hε.trans h'.1.1,h'.1.2⟩,h'.2⟩
  refine ⟨hm (parabolicPoint 0 x)
    ⟨⟨le_rfl,T.coe_nonneg⟩,Metric.mem_closedBall_self R.coe_nonneg⟩,
    fun p h ↦ hK _ (hm p h),?_⟩
  intro i j
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun p hp' q hq' ↦ ?_
  have hh := hl.dist_le_mul _ (hp p hp') _ (hp q hq')
  have he : dist (P p) (P q) = dist p q := by
    dsimp only [P]
    rw [dist_parabolicPoint,add_sub_add_left_eq_sub,
      ← dist_parabolicPoint p.time q.time,parabolicPoint_time_space,parabolicPoint_time_space]
  rw [he,dist_eq_norm] at hh
  rw [dist_eq_norm]
  exact (Matrix.norm_apply_le_norm (A (P p) - A (P q))).trans hh

end KAWA.OpenDomain
