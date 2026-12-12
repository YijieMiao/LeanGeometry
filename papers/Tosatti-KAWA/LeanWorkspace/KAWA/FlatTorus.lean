module

public import LeanWorkspace.KAWA.TorusWinding
public import LeanWorkspace.KAWA.GromovHausdorff
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A degenerating family of flat tori

The Euclidean plane modulo the lattice spanned by (1,0) and (a,a²).
All distances here are actual quotient distances. The projection in the
original marking is the first circle coordinate, not the real part in the
deformed Euclidean plane.
-/

public section
noncomputable section

namespace KAWA.Flat
open scoped NNReal
open Set Filter
abbrev Circle := AddCircle (1 : ℝ)

/-- The coordinate change carrying the quadratic form to the Euclidean one. -/
@[expose] def shear (a : ℝ) (v : ℝ × ℝ) : ℂ := ⟨v.1 + a * v.2, a ^ 2 * v.2⟩

theorem norm_shear_sq (a : ℝ) (v : ℝ × ℝ) : ‖shear a v‖ ^ 2 = torusForm a v := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  dsimp [shear, torusForm]
  ring

theorem continuous_shear (a : ℝ) : Continuous (shear a) := by
  rw [show shear a = fun v : ℝ × ℝ =>
      ((v.1 + a * v.2 : ℝ) : ℂ) + (↑(a ^ 2 * v.2) : ℂ) * Complex.I from
    funext fun _ => Complex.mk_eq_add_mul_I _ _]
  fun_prop

/-- The inverse shearing map, then reduction of both coordinates modulo one. -/
@[expose] def reduce (a : Set.Ioi (0 : ℝ)) : ℂ →+ Circle × Circle where
  toFun z := (↑(z.re - a.val * (z.im / a.val ^ 2)), ↑(z.im / a.val ^ 2))
  map_zero' := by simp
  map_add' z w := by
    simp only [Complex.add_re, Complex.add_im, add_div, mul_add, add_sub_add_comm,
      AddCircle.coe_add, Prod.mk_add_mk]

theorem continuous_reduce (a : Set.Ioi (0 : ℝ)) : Continuous (reduce a) := by
  exact ((AddCircle.continuous_mk' (1 : ℝ)).comp
    (Complex.continuous_re.sub (continuous_const.mul
      (Complex.continuous_im.div_const (a.val ^ 2))))).prodMk
    ((AddCircle.continuous_mk' (1 : ℝ)).comp (Complex.continuous_im.div_const (a.val ^ 2)))

theorem reduce_shear (a : Set.Ioi (0 : ℝ)) (v : ℝ × ℝ) :
    reduce a (shear a.val v) = (↑v.1, ↑v.2) := by
  have ha : a.val ≠ 0 := ne_of_gt a.property
  change ((↑(v.1 + a.val * v.2 - a.val * (a.val ^ 2 * v.2 / a.val ^ 2)) : Circle),
    (↑(a.val ^ 2 * v.2 / a.val ^ 2) : Circle)) = _
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 ha), add_sub_cancel_right]

instance closed_lattice (a : Set.Ioi (0 : ℝ)) : IsClosed ((reduce a).ker : Set ℂ) :=
  isClosed_singleton.preimage (continuous_reduce a)

/-- Euclidean quotient with its norm metric. -/
abbrev Torus (a : Set.Ioi (0 : ℝ)) := ℂ ⧸ (reduce a).ker

private theorem circle_rep (x : Circle) :
    ∃ r : ℝ, r ∈ Icc (0 : ℝ) 1 ∧ (r : Circle) = x := by
  induction x using QuotientAddGroup.induction_on with
  | _ t =>
    refine ⟨Int.fract t, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    rw [Int.fract, AddCircle.coe_sub, sub_eq_self]
    exact (AddCircle.coe_eq_zero_iff _).mpr ⟨⌊t⌋, by simp⟩

theorem reduce_surjective (a : Set.Ioi (0 : ℝ)) : Function.Surjective (reduce a) := by
  rintro ⟨x,y⟩
  obtain ⟨s, _, rfl⟩ := circle_rep x
  obtain ⟨t, _, rfl⟩ := circle_rep y
  exact ⟨shear a.val (s,t), reduce_shear a (s,t)⟩

/-- A marking by the same product of circles for all parameters. -/
@[expose] def marking (a : Set.Ioi (0 : ℝ)) : Torus a ≃+ Circle × Circle :=
  QuotientAddGroup.quotientKerEquivOfSurjective (reduce a) (reduce_surjective a)

theorem marking_mk (a : Set.Ioi (0 : ℝ)) (z : ℂ) :
    marking a (z : Torus a) = reduce a z := rfl

instance compact_torus (a : Set.Ioi (0 : ℝ)) : CompactSpace (Torus a) := by
  let f : ℝ × ℝ → Torus a := fun v => ↑(shear a.val v)
  have hf : Continuous f := QuotientAddGroup.continuous_mk.comp (continuous_shear a.val)
  have hr : f '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨s, hs, hs'⟩ := circle_rep (marking a x).1
    obtain ⟨t, ht, ht'⟩ := circle_rep (marking a x).2
    refine ⟨(s,t), ⟨hs,ht⟩, (marking a).injective ?_⟩
    exact (reduce_shear a (s,t)).trans (Prod.ext hs' ht')
  exact isCompact_univ_iff.mp (hr ▸ (isCompact_Icc.prod isCompact_Icc).image hf)

/-- The quotient has the topology of the fixed product of two circles. -/
@[expose] def homeomorph (a : Set.Ioi (0 : ℝ)) : Torus a ≃ₜ Circle × Circle :=
  Continuous.homeoOfEquivCompactToT2 (f := (marking a).toEquiv)
    ((QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr (continuous_reduce a))

private theorem mod_int (r : ℝ) (k : ℤ) : ((r + k : ℝ) : Circle) = (r : Circle) := by
  rw [AddCircle.coe_add, add_eq_left]
  exact (AddCircle.coe_eq_zero_iff _).mpr ⟨k, by simp⟩

theorem dist_sq_le (a : Set.Ioi (0 : ℝ)) (ha : a.val ≤ 1) (p q : Torus a) :
    dist p q ^ 2 ≤ 2 * a.val ^ 2 := by
  obtain ⟨x, _, hx⟩ := circle_rep (marking a (p-q)).1
  obtain ⟨y, _, hy⟩ := circle_rep (marking a (p-q)).2
  obtain ⟨k, l, h⟩ := exists_torusForm_le a.property ha x y
  let v : ℝ × ℝ := (x + k, y + l)
  have hv : (↑(shear a.val v) : Torus a) = p - q := by
    apply (marking a).injective
    rw [marking_mk, reduce_shear]
    exact Prod.ext ((mod_int x k).trans hx) ((mod_int y l).trans hy)
  rw [dist_eq_norm, ← hv]
  exact (pow_le_pow_left₀ (norm_nonneg _) QuotientAddGroup.norm_mk_le_norm 2).trans
    ((norm_shear_sq _ v).trans_le h)

/-- The parameter is strictly positive for every nonnegative time. -/
@[expose] def parameter (t : ℝ≥0) : Set.Ioi (0 : ℝ) := ⟨1 / (1 + t.val),
    one_div_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one t.property)⟩

theorem parameter_le (t : ℝ≥0) : (parameter t).val ≤ 1 := by
  change 1 / (1 + t.val) ≤ 1
  rw [one_div]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right t.property)

theorem eventually_small_dist (ε : Set.Ioi (0 : ℝ)) :
    ∃ T : ℝ≥0, ∀ t ≥ T, ∀ p q : Torus (parameter t), dist p q < ε.val := by
  have he : 0 < ε.val := ε.property
  refine ⟨⟨2 / ε.val, by positivity⟩, ?_⟩
  intro t ht p q
  have h : 2 / ε.val ≤ t.val := ht
  have h' : 2 * (parameter t).val < ε.val := by
    change 2 * (1 / (1 + t.val)) < ε.val
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one t.property)]
    linarith only [he, (div_le_iff₀ he).mp h]
  have hs := dist_sq_le (parameter t) (parameter_le t) p q
  have h₀ : 0 < (parameter t).val := (parameter t).property
  exact (lt_of_pow_lt_pow_left₀ 2 he.le) (by
    nlinarith only [hs, sq_nonneg (parameter t).val, h', he, h₀])

theorem collapses_to_point :
    GHConverges (fun t => Torus (parameter t)) Unit := by
  intro ε
  obtain ⟨T,hT⟩ := eventually_small_dist ε
  refine ⟨T, fun t ht => ghClose_of_surjective (fun _ => ()) (fun _ => ⟨0, rfl⟩) ?_⟩
  intro p q
  simpa only [dist_self, sub_zero, abs_dist] using (hT t ht p q).le

theorem not_converges_to_circle :
    ¬ GHConverges (fun t => Torus (parameter t)) Circle := by
  let ε : Set.Ioi (0 : ℝ) := ⟨1/4, by norm_num⟩
  intro h
  obtain ⟨s,hs⟩ := h ε
  obtain ⟨t,ht⟩ := eventually_small_dist ε
  refine not_ghClose_of_small_dist (↑((1:ℝ)/2) : Circle) 0 ?_ (hs (max s t) (le_max_left _ _))
  intro p q
  have hsmall := ht (max s t) (le_max_right _ _) p q
  rw [dist_zero_right, AddCircle.norm_half_period_eq, abs_one]
  change dist p q < 1 / 4 at hsmall
  change dist p q + 1 / 4 < 1 / 2
  linarith

end KAWA.Flat
