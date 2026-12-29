module

public import CTNormalLevi
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform positivity in a split chart

Collins–Tosatti, *Kähler currents and null loci*, arXiv:1304.5216v5,
pp. 14–15, (3.2), on the complement of the polar divisor.

Subtract the known tangential lower bound at the projected point. This
cancels the possibly singular Hessian. The remaining continuous terms,
including all mixed entries, are controlled on a compact set of unit
directions. A common normal coefficient works in a neighborhood of the
entire compact set, even when it meets the divisor.
-/

public section
noncomputable section
namespace KAWA.CT
open Matrix Set Filter
open scoped ContDiff Topology MatrixOrder ComplexOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "V" => (ι → ℂ)
local notation "W" => (κ → ℂ)
local notation "M" => Matrix ι ι ℂ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Testing on the unit sphere of the chart's norm suffices for matrix order.
The sphere need not come from the metric in the lower bound. -/
theorem le_of_lineValue_le_sphere {H G : M} (hH : H.IsHermitian) (hG : G.IsHermitian)
    (h : ∀ v ∈ Metric.sphere (0 : V) 1, lineValue H v ≤ lineValue G v) : H ≤ G := by
  refine le_of_lineValue_le hH hG fun v ↦ ?_
  by_cases hv : v = 0
  · simp only [hv, lineValue, mulVec_zero, dotProduct_zero, le_refl]
  have hpos := norm_pos_iff.mpr hv
  have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le,
      inv_mul_cancel₀ hpos.ne']
  have he := h _ hu
  rw [lineValue_smul_right, lineValue_smul_right] at he
  exact le_of_mul_le_mul_left he (sq_pos_of_pos (inv_pos.mpr hpos))

/-- Uniform absorption of the mixed terms. Only positivity in the kernel
of the normal coordinates is required on the compact set. No matrix
coefficient bound or choice of neighborhood is assumed. -/
theorem exists_normal_domination (N : V →L[ℂ] E) {K : Set V} (hK : IsCompact K)
    (D : V × V → ℝ)
    (hc : ∀ x ∈ K, ∀ v ∈ Metric.sphere (0 : V) 1, ContinuousAt D (x, v))
    (hp : ∀ x ∈ K, ∀ v ∈ Metric.sphere (0 : V) 1, N v = 0 → 0 < D (x, v)) :
    ∃ U : Set V, IsOpen U ∧ K ⊆ U ∧
      ∀ᶠ A : ℝ in atTop, ∀ x ∈ U, ∀ v ∈ Metric.sphere (0 : V) 1,
        0 < D (x, v) + A * ‖N v‖ ^ 2 := by
  let F : ℝ → V × V → ℝ := fun a p ↦ D p + a * ‖N p.2‖ ^ 2
  let T := fun a ↦ interior {p | 0 < F a p}
  have hm (p : V × V) {a b : ℝ} (hab : a ≤ b) : F a p ≤ F b p :=
    add_le_add_right (mul_le_mul_of_nonneg_right hab (sq_nonneg _)) _
  have ht : Monotone T := by
    intro a b hab
    exact interior_mono fun p h ↦ lt_of_lt_of_le h (hm p hab)
  have hS := isCompact_sphere (0 : V) 1
  have hcov : K ×ˢ Metric.sphere (0 : V) 1 ⊆ ⋃ a, T a := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    obtain ⟨a, ha⟩ : ∃ a, 0 < F a (x, v) := by
      by_cases h : N v = 0
      · exact ⟨0, by simpa only [F, zero_mul, add_zero] using hp x hx v hv h⟩
      · obtain ⟨a, ha⟩ := exists_gt (-D (x, v) / ‖N v‖ ^ 2)
        refine ⟨a, ?_⟩
        unfold F
        rw [add_comm]
        exact neg_lt_iff_pos_add.mp ((div_lt_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr h))).mp ha)
    have hca : ContinuousAt (F a) (x, v) :=
      (hc x hx v hv).add (continuousAt_const.mul
        (((N.continuous.comp continuous_snd).norm.pow 2).continuousAt))
    exact mem_iUnion.mpr ⟨a, mem_interior_iff_mem_nhds.mpr
      (continuousAt_const.eventually_lt hca ha)⟩
  obtain ⟨a, ha⟩ := (hK.prod hS).elim_directed_cover T (fun _ ↦ isOpen_interior)
    hcov ht.directed_le
  obtain ⟨U, _, hU, _, hKU, hS', hu⟩ := generalized_tube_lemma hK hS isOpen_interior ha
  refine ⟨U, hU, hKU, ?_⟩
  filter_upwards [eventually_ge_atTop a] with b hb
  intro x hx v hv
  exact lt_of_lt_of_le (interior_subset (hu (show (x, v) ∈ _ from ⟨hx, hS' hv⟩))) (hm (x, v) hb)

/-- Local potential in normal coordinates `N` and tangential coordinates `P`.
The smooth term `g` includes the ambient metric weight. Divisorial logarithms
in the tangential coordinates can remain in `f`. -/
@[expose] def normalExtension (P : V →L[ℂ] W) (N : V →L[ℂ] E)
    (f : W → ℝ) (g : V → ℝ) (A : ℝ) (x : V) : ℝ :=
  f (P x) + A * ‖N x‖ ^ 2 + g x

omit [Fintype ι] [Fintype κ] in
theorem normalExtension_restrict (P : V →L[ℂ] W) (J : W →L[ℂ] V) (N : V →L[ℂ] E)
    (hP : ∀ y, P (J y) = y) (hN : ∀ y, N (J y) = 0) (f : W → ℝ) (g : V → ℝ)
    (A : ℝ) (y : W) : normalExtension P N f g A (J y) = f y + g (J y) := by
  simp only [normalExtension, hP, hN, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, add_zero]

theorem contDiffAt_normalExtension {P : V →L[ℂ] W} (N : V →L[ℂ] E)
    {f : W → ℝ} {g : V → ℝ} {A : ℝ} {x : V} {m : ℕ∞ω}
    (hf : ContDiffAt ℝ m f (P x)) (hg : ContDiffAt ℝ m g x) :
    ContDiffAt ℝ m (normalExtension P N f g A) x :=
  ((hf.comp x (P.restrictScalars ℝ).contDiff.contDiffAt).add
    (((N.restrictScalars ℝ).contDiff.norm_sq ℂ).contDiffAt.const_smul A)).add hg

variable [DecidableEq ι] [DecidableEq κ]

theorem lineValue_levi_normalExtension {P : V →L[ℂ] W} (N : V →L[ℂ] E)
    {f : W → ℝ} {g : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f (P x))
    (hg : ContDiffAt ℝ 2 g x) (A : ℝ) (v : V) :
    lineValue (levi (normalExtension P N f g A) x) v =
      lineValue (levi f (P x)) (P v) + A * ‖N v‖ ^ 2 + lineValue (levi g x) v := by
  have hp : ContDiffAt ℝ 2 (f ∘ P) x := hf.comp x (P.restrictScalars ℝ).contDiff.contDiffAt
  have hn : ContDiffAt ℝ 2 (fun y ↦ A * ‖N y‖ ^ 2) x :=
    ((N.restrictScalars ℝ).contDiff.norm_sq ℂ).contDiffAt.const_smul A
  change lineValue (levi (fun y ↦ (f ∘ P) y + A * ‖N y‖ ^ 2 + g y) x) v = _
  rw [levi_add (hp.add hn) hg, levi_add hp hn, lineValue_add, lineValue_add,
    lineValue_levi_normal, lineValue_levi_comp P hf]

end KAWA.CT
