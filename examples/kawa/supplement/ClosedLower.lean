module

public import CutoffError
import Mathlib.Tactic.Ring
import DifferentialGeometry.Analysis.Schauder.Holder.Interpolation

/-!
# Lower jets from bounded classical derivatives up to the initial face

The auxiliary exponent zero controls the two seminorms by twice their
suprema. There is no Hölder hypothesis on the real Hessian. Time derivatives
are taken within the closed interval, using affine continuations only for
the interpolation step.
-/

public section
namespace KAWA.Cutoff
open Set Filter
open scoped Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder

set_option maxHeartbeats 1100000

private theorem continue_time {u v : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (h : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (v t) (Icc 0 T) t) :
    ∃ w : ℝ → ℝ, EqOn w u (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, HasDerivAt w (v t) t := by
  let line := fun s t => u s + (t - s) * v s
  let w := fun t => if t < 0 then line 0 t else if T < t then line T t else u t
  have he : EqOn w u (Icc 0 T) := fun t ht => by
    simp only [w, ite_eq_right (not_lt.mpr ht.1), ite_eq_right (not_lt.mpr ht.2)]
  have hd (s : ℝ) : HasDerivAt (line s) (v s) s := by
    simpa [line] using ((((hasDerivAt_id' s).sub_const s).mul_const (v s)).const_add (u s))
  refine ⟨w,he,?_⟩
  intro t ht
  have h' := (h t ht).congr (fun _ hy => he hy) (he ht)
  rcases ht.1.eq_or_lt with ht₀ | ht₀
  · subst t
    have hl : HasDerivWithinAt w (v 0) (Iio 0) 0 :=
      (hd 0).hasDerivWithinAt.congr
        (fun t ht => ite_eq_left (show t < 0 from ht)) (by rw [he ht]; simp [line])
    apply (h'.union hl).hasDerivAt
    filter_upwards [gt_mem_nhds hT] with t ht'
    exact (le_or_gt 0 t).imp (fun h0 => ⟨h0,ht'.le⟩) id
  rcases ht.2.eq_or_lt with ht₁ | ht₁
  · subst t
    have hr : HasDerivWithinAt w (v T) (Ioi T) T :=
      (hd T).hasDerivWithinAt.congr (fun t ht => by
        have hh : T < t := ht
        simp only [w, ite_eq_right (not_lt.mpr (hT.trans hh).le), ite_eq_left hh])
        (by rw [he ht]; simp [line])
    apply (h'.union hr).hasDerivAt
    filter_upwards [lt_mem_nhds hT] with t ht'
    exact (le_or_gt t T).imp (fun h1 => ⟨ht'.le,h1⟩) id
  exact h'.hasDerivAt (Icc_mem_nhds ht₀ ht₁)

private theorem at_zero {E F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F]
    {A : Set E} {w : E → F} {C : ℝ≥0} (h : ∀ p ∈ A, ‖w p‖ ≤ C) :
    HolderWith (2 * C) 0 (A.domRestrict w) := by
  intro p q
  rw [edist_dist, NNReal.coe_zero, ENNReal.rpow_zero, mul_one, ENNReal.ofReal_le_coe]
  rw [dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h _ p.property) (h _ q.property))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α T R r C : ℝ≥0} {u v : ℝ → V → ℝ} {x : V}

/-- Continue time slices without changing any spatial derivative on the
closed interval. The exponent-zero gauge is bounded by eight times the
simultaneous supremum of the value and classical derivatives. -/
theorem bounded_continuation (hT : 0 < T)
    (h : ∀ p ∈ cylinder x R T,
      ContDiffAt ℝ 2 (u p.time) p.space ∧
      HasDerivWithinAt (fun t => u t p.space) (v p.time p.space) (Icc 0 T) p.time ∧
      ‖u p.time p.space‖ ≤ C ∧ ‖fderiv ℝ (u p.time) p.space‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (u p.time)) p.space‖ ≤ C ∧ ‖v p.time p.space‖ ≤ C) :
    ∃ w : ℝ → V → ℝ, EqOn w u (Icc 0 T) ∧
      (∀ p ∈ cylinder x R T, HasDerivAt (fun t => w t p.space) (v p.time p.space) p.time) ∧
      IsParabolicC2On (cylinder x R T) w ∧
      eParabolicC2HolderGaugeOn 0 (cylinder x R T) w ≤ ↑((8 : ℝ≥0) * C) := by
  have hw (z : V) : ∃ a : ℝ → ℝ, EqOn a (fun t => u t z) (Icc 0 T) ∧
      (z ∈ Metric.closedBall x R → ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt a (v t z) t) := by
    by_cases hz : z ∈ Metric.closedBall x R
    · obtain ⟨a,he,hd⟩ := continue_time (u := fun t => u t z) (v := fun t => v t z)
        (show 0 < (T : ℝ) from hT) (fun t ht => (h (parabolicPoint t z) ⟨ht,hz⟩).2.1)
      exact ⟨a,he,fun _ => hd⟩
    exact ⟨fun t => u t z,fun _ _ => rfl,fun h' => (hz h').elim⟩
  choose a he hd using hw
  let w := fun t z => a z t
  have eq : EqOn w u (Icc 0 T) := fun _ ht => funext fun z => he z ht
  have dt : ∀ p ∈ cylinder x R T,
      HasDerivAt (fun t => w t p.space) (v p.time p.space) p.time :=
    fun p hp => hd p.space hp.2 p.time hp.1
  refine ⟨w,eq,dt,⟨fun p hp => (eq hp.1).symm ▸ (h p hp).1,
    fun p hp => (dt p hp).differentiableAt⟩,?_⟩
  have ht (p) (hp : p ∈ cylinder x R T) : ‖parabolicTimeDerivative w p‖ ≤ C := by
    change ‖deriv (fun t => w t p.space) p.time‖ ≤ C
    rw [(dt p hp).deriv]
    exact (h p hp).2.2.2.2.2
  have hs (j : ℕ) (hj : j < 3) (p) (hp : p ∈ cylinder x R T) :
      ‖parabolicSpatialJet j w p‖ ≤ C := by
    unfold parabolicSpatialJet
    rw [eq hp.1]
    have hn := (h p hp).2.2
    match j with
    | 0 => rw [norm_iteratedFDeriv_zero]; exact hn.1
    | 1 => rw [norm_iteratedFDeriv_one]; exact hn.2.1
    | 2 =>
      rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]
      exact hn.2.2.1
    | j+3 => exact (not_lt.mpr (Nat.le_add_left _ _) hj).elim
  refine (eParabolicC2HolderGaugeOn_le (fun _ => C) C (2*C) (2*C) hs ht
    (at_zero (hs 2 (by decide))) (at_zero ht)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.coe_mul,
    ENNReal.coe_ofNat]
  norm_num
  ring

private theorem lower_lip (hr : r < R) (hu : IsParabolicC2On (cylinder x R T) u)
    (h : eParabolicC2HolderGaugeOn 0 (cylinder x R T) u ≤ C) :
    LipschitzOnWith ((5 + 2 / (R-r)) * C) (lower u) (cylinder x r T) := by
  let Q := parabolicCylinder (Icc (0 : ℝ) (T : ℝ)) (Metric.ball x (R : ℝ))
  have hsub : Q ⊆ cylinder x R T := fun _ hp => ⟨hp.1, Metric.ball_subset_closedBall hp.2⟩
  have hu' : IsParabolicC2On Q u :=
    ⟨fun p hp => hu.1 p (hsub hp), fun p hp => hu.2 p (hsub hp)⟩
  have hj := lipschitzOnWith_parabolicSpatialJet_one_of_buffered_ball
    (convex_Icc _ _) x (r := r) (R-r) (tsub_pos_of_lt hr)
    (by rw [NNReal.coe_sub hr.le]; linarith)
    hu' ((eParabolicC2HolderGaugeOn_mono hsub 0 u).trans h)
  have hv := (lipschitzOnWith_parabolicValue_of_parabolicC2HolderGaugeOn_of_convex
    (convex_Icc _ _) (convex_closedBall x (R : ℝ)) hu h).mono
      (cylinder_mono hr.le le_rfl)
  let e := continuousMultilinearCurryFin1 ℝ V ℝ
  have he (p : ParabolicPoint V) : e (parabolicSpatialJet 1 u p) =
      fderiv ℝ (u p.time) p.space := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [e, parabolicSpatialJet, continuousMultilinearCurryFin1_apply,
      iteratedFDeriv_one_apply, Fin.snoc_zero]
  have hd : LipschitzOnWith (bufferedParabolicSpatialGradientConst C (R-r))
      (fun p => fderiv ℝ (u p.time) p.space) (cylinder x r T) := by
    intro p hp q hq
    dsimp only
    rw [← he p, ← he q, e.isometry.edist_eq]
    exact hj hp hq
  have hc : max (2 * C) (bufferedParabolicSpatialGradientConst C (R-r)) =
      (5 + 2 / (R-r)) * C := by
    unfold bufferedParabolicSpatialGradientConst
    rw [max_eq_right (by
      exact le_trans (show 2 * C ≤ 5 * C by gcongr; norm_num) (le_add_right le_rfl))]
    ring
  rw [← hc]
  exact hv.prodMk hd

/-- A lower-jet estimate which does not take a Hölder bound for the Hessian. -/
theorem lower_of_bounded (ha : α ≤ 1) (hr : r < R)
    (hu : IsParabolicC2On (cylinder x R T) u)
    (h : eParabolicC2HolderGaugeOn 0 (cylinder x R T) u ≤ ↑((8 : ℝ≥0) * C)) :
    Controlled α (max 16 ((5 + 2 / (R-r)) * 8) * C) (cylinder x r T) (lower u) := by
  have hl := (lower_lip hr hu h).to_restrict
  have hn (p) (hp : p ∈ cylinder x r T) : ‖lower u p‖ ≤ ↑((8 : ℝ≥0) * C) := by
    have h' := cylinder_mono hr.le le_rfl hp
    rw [lower,Prod.norm_def]
    refine max_le ?_ ?_
    · simpa only [parabolicSpatialJet,norm_iteratedFDeriv_zero] using
        parabolicSpatialJet_norm_le h (show 0 ≤ 2 by decide) h'
    · simpa only [parabolicSpatialJet,norm_iteratedFDeriv_one] using
        parabolicSpatialJet_norm_le h (show 1 ≤ 2 by decide) h'
  constructor
  · intro p hp
    exact (hn p hp).trans (NNReal.coe_le_coe.mpr (by gcongr; exact le_max_of_le_left (by norm_num)))
  · rw [max_mul, show (16 : ℝ≥0) = 2*8 by norm_num, mul_assoc, mul_assoc]
    exact (at_zero hn).of_le_of_le hl.holderWith (by positivity) ha

end KAWA.Cutoff
