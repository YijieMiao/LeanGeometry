module

public import Mathlib.Data.Sym.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-! # The pointwise part of the dimension lift

Section 3 of *The first two-valued boundary frequency and the geometry of the
branch locus*. Horizontal coordinates are displacements from the chosen center.
The lift is used off the added axis. No Sobolev representative on the axis is chosen.
-/

public section
noncomputable section
namespace BoundaryMinimizers

variable {Q : ℕ} {E X Y : Type*} [AddCommGroup E] [Module ℝ E]

/-- Dilation of every sheet, including repeated sheets. -/
@[expose] def dilate (a : ℝ) (s : Sym E Q) : Sym E Q := s.map (a • ·)

theorem dilate_mul (a b : ℝ) (s : Sym E Q) :
    dilate a (dilate b s) = dilate (a * b) s := by
  simp only [dilate, Sym.map_map, Function.comp_def, smul_smul]

@[simp] theorem dilate_one (s : Sym E Q) : dilate 1 s = s := by
  simp [dilate]

variable [SeminormedAddCommGroup Y]

/-- Formula (3.1) restricted to the punctured radial fiber. -/
def radialLift (u : X → ℝ → Sym E Q) (x : X) (y : Y) (_ : y ≠ 0) : Sym E Q :=
  dilate ‖y‖⁻¹ (u x ‖y‖)

theorem radialLift_norm_invariant (u : X → ℝ → Sym E Q) (x : X) {y y' : Y}
    (hy : y ≠ 0) (hy' : y' ≠ 0) (h : ‖y‖ = ‖y'‖) :
    radialLift u x y hy = radialLift u x y' hy' := by simp [radialLift, h]

theorem recover_from_radialLift [NormedSpace ℝ Y] (u : X → ℝ → Sym E Q) (x : X) {t : ℝ}
    (ht : 0 < t) {e : Y} (he : ‖e‖ = 1) (hy : t • e ≠ 0) :
    dilate t (radialLift u x (t • e) hy) = u x t := by
  simp [radialLift, norm_smul, Real.norm_eq_abs, abs_of_pos ht, he, dilate_mul, ht.ne']

/-- Homogeneity equivalence in Theorem 3.1, with a unit radial direction for the reverse
implication. In the paper the fiber is Euclidean three-space. -/
theorem radialLift_homogeneous_iff [SMul ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (u : X → ℝ → Sym E Q) (α : ℝ) (e : Z) (he : ‖e‖ = 1) :
    (∀ (r : ℝ) (hr : 0 < r) (x : X) (y : Z) (hy : y ≠ 0),
      radialLift u (r • x) (r • y) (smul_ne_zero hr.ne' hy) =
        dilate (r ^ (α - 1)) (radialLift u x y hy)) ↔
    (∀ (r : ℝ), 0 < r → ∀ (x : X) (t : ℝ), 0 < t →
      u (r • x) (r * t) = dilate (r ^ α) (u x t)) := by
  have scale (r t : ℝ) (hr : 0 < r) (ht : 0 < t) :
      (r * t)⁻¹ * r ^ α = r ^ (α - 1) * t⁻¹ := by
    rw [Real.rpow_sub_one hr.ne']
    field_simp
  constructor
  · intro h r hr x t ht
    have he' : e ≠ 0 := fun h0 => by simp [h0] at he
    have h' := h r hr x (t • e) (smul_ne_zero ht.ne' he')
    simp only [radialLift, norm_smul, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos ht,
      he, mul_one, dilate_mul] at h'
    have h'' := congrArg (dilate (r*t)) h'
    rw [dilate_mul, mul_inv_cancel₀ (mul_pos hr ht).ne', dilate_one,
      dilate_mul, ← scale r t hr ht, ← mul_assoc,
      mul_inv_cancel₀ (mul_pos hr ht).ne', one_mul] at h''
    exact h''
  · intro h r hr x y hy
    simp only [radialLift, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      h r hr x ‖y‖ (norm_pos_iff.mpr hy), dilate_mul, scale r ‖y‖ hr (norm_pos_iff.mpr hy)]

/-- Algebraic cancellation in (3.2), once height and energy have been evaluated. -/
theorem frequency_ratio_sub_one {r H : ℝ} (hr : 0 < r) (hH : 0 < H) (D : ℝ) :
    r * (4 * Real.pi * (D - H / r)) / (4 * Real.pi * H) = r * D / H - 1 := by
  field_simp [Real.pi_ne_zero, hr.ne', hH.ne']

end BoundaryMinimizers
