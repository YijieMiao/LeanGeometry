module

public import CutoffError
import DifferentialGeometry.Analysis.Schauder.Holder.Interpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Lipschitz estimates on the entire closed parabolic cylinder

Use the spatial scale estimate of Qin and contributors, DifferentialGeometry
v1.0.0, Schauder.Holder.Interpolation, on a difference of time slices.
The time mean value estimate uses derivatives relative to the closed time
interval itself. Both endpoints and arbitrary normed vector targets are
allowed. No spatial buffer or regularity of the time derivative is needed.
-/

public section
namespace KAWA.Cutoff
open Set
open scoped NNReal
open DifferentialGeometry.Analysis.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {C T : ℝ≥0} {u v : ℝ → E → F}
local notation "J" => Icc (0 : ℝ) (T : ℝ)
local notation "Q" => parabolicCylinder J (univ : Set E)

private theorem gradient_time {f g : E → F} {t s : ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hDf : LipschitzWith C (fderiv ℝ f)) (hDg : LipschitzWith C (fderiv ℝ g))
    (h : ∀ y, dist (f y) (g y) ≤ C * dist t s) (x : E) :
    dist (fderiv ℝ f x) (fderiv ℝ g x) ≤ 4 * C * Real.sqrt |t-s| := by
  by_cases he : t = s
  · have hfg : f = g := funext fun y ↦ dist_le_zero.mp (by simpa [he] using h y)
    simp [hfg,he]
  have hD : fderiv ℝ (f-g) = fun z ↦ fderiv ℝ f z - fderiv ℝ g z :=
    funext fun z ↦ fderiv_sub (hf z) (hg z)
  have hH : HolderWith (C+C) 1 (fderiv ℝ (f-g)) := by
    rw [hD]
    exact (hDf.sub hDg).holderWith
  have hB (y : E) : ‖(f-g) y‖ ≤ (C * nndist t s : ℝ≥0) := by
    rw [Pi.sub_apply,← dist_eq_norm,NNReal.coe_mul,coe_nndist]
    exact h y
  have hs : 0 < Real.sqrt |t-s| := Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr he))
  have hr := norm_fderiv_le_at_scale (M := C * nndist t s) (hf.sub hg) hH hB hs x
  rw [dist_eq_norm,← show fderiv ℝ (f-g) x = _ from congrFun hD x]
  refine hr.trans_eq ?_
  rw [NNReal.coe_mul,coe_nndist,Real.dist_eq,NNReal.coe_add,NNReal.coe_one,Real.rpow_one]
  have hsq := Real.sq_sqrt (abs_nonneg (t-s))
  field_simp
  nlinarith only [congrArg (fun a : ℝ ↦ (C : ℝ) * a) hsq]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem parabolic_lip {A B : ℝ≥0}
    (ht : ∀ t ∈ J, ∀ s ∈ J, ∀ x, dist (u t x) (u s x) ≤ A * Real.sqrt |t-s|)
    (hx : ∀ s ∈ J, LipschitzWith B (u s)) :
    LipschitzOnWith (A+B) (fun p ↦ u p.time p.space) Q := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  have hd : dist p q = max (Real.sqrt |p.time-q.time|) (dist p.space q.space) := by
    rw [Real.sqrt_eq_rpow]
    exact dist_parabolicPoint p.time q.time p.space q.space
  rw [NNReal.coe_add,add_mul]
  refine (dist_triangle _ (u q.time p.space) _).trans (add_le_add ?_ ?_)
  · exact (ht p.time hp.1 q.time hq.1 p.space).trans
      (mul_le_mul_of_nonneg_left (by rw [hd]; exact le_max_left _ _) A.coe_nonneg)
  · exact ((hx q.time hq.1).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (by rw [hd]; exact le_max_right _ _) B.coe_nonneg)

/-- A common bound on the spatial Hessian and the time derivative
suffices to bound the gradient increments on the whole cylinder.
No bound on the value or on the gradient is needed. -/
theorem whole_gradient_lipschitz
    (h : ∀ p ∈ Q, ContDiffAt ℝ 2 (u p.time) p.space ∧
      HasDerivWithinAt (fun t ↦ u t p.space) (v p.time p.space) J p.time ∧
      ‖fderiv ℝ (fderiv ℝ (u p.time)) p.space‖ ≤ C ∧ ‖v p.time p.space‖ ≤ C) :
    LipschitzOnWith (5*C) (fun p ↦ fderiv ℝ (u p.time) p.space) Q := by
  have H (t : ℝ) (ht : t ∈ J) (x : E) := h (parabolicPoint t x) ⟨ht,mem_univ x⟩
  have hD (t : ℝ) (ht : t ∈ J) : Differentiable ℝ (u t) :=
    fun x ↦ (H t ht x).1.differentiableAt two_ne_zero
  have hx (t : ℝ) (ht : t ∈ J) : LipschitzWith C (fderiv ℝ (u t)) :=
    lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (fun x ↦ ((H t ht x).1.fderiv_right (m := 1) (by norm_num)).differentiableAt_one)
      (fun x ↦ NNReal.coe_le_coe.mp (H t ht x).2.2.1)
  have ht (x : E) : LipschitzOnWith C (fun t ↦ u t x) J :=
    (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := fun t ↦ v t x)
      (fun t ht ↦ (H t ht x).2.1) (fun t ht ↦ NNReal.coe_le_coe.mp (H t ht x).2.2.2)
  rw [show 5*C = 4*C+C by ring]
  apply parabolic_lip (u := fun t ↦ fderiv ℝ (u t)) _ hx
  intro t ht' s hs x
  rw [NNReal.coe_mul,NNReal.coe_ofNat]
  exact gradient_time (hD _ ht') (hD _ hs) (hx _ ht') (hx _ hs)
    (fun y ↦ (ht y).dist_le_mul t ht' s hs) x

/-- If the value and first derivative obey the same bound, then both
lower jets are Lipschitz with the very same constant. -/
theorem whole_lower_lipschitz
    (h : ∀ p ∈ Q, ContDiffAt ℝ 2 (u p.time) p.space ∧
      HasDerivWithinAt (fun t ↦ u t p.space) (v p.time p.space) J p.time ∧
      ‖u p.time p.space‖ ≤ C ∧ ‖fderiv ℝ (u p.time) p.space‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (u p.time)) p.space‖ ≤ C ∧ ‖v p.time p.space‖ ≤ C) :
    LipschitzOnWith (5*C) (lower u) Q := by
  have H (t : ℝ) (ht : t ∈ J) (x : E) := h (parabolicPoint t x) ⟨ht,mem_univ x⟩
  have hx (t : ℝ) (ht : t ∈ J) : LipschitzWith C (u t) :=
    lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (fun x ↦ (H t ht x).1.differentiableAt two_ne_zero)
      (fun x ↦ NNReal.coe_le_coe.mp (H t ht x).2.2.2.1)
  have ht (x : E) : LipschitzOnWith C (fun t ↦ u t x) J :=
    (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := fun t ↦ v t x)
      (fun t ht ↦ (H t ht x).2.1) (fun t ht ↦ NNReal.coe_le_coe.mp (H t ht x).2.2.2.2.2)
  have hv : LipschitzOnWith (4*C+C) (fun p ↦ u p.time p.space) Q := by
    apply parabolic_lip (u := u) _ hx
    intro t ht' s hs x
    rw [NNReal.coe_mul,NNReal.coe_ofNat]
    by_cases h₁ : Real.sqrt |t-s| ≤ 1
    · have h' := (ht x).dist_le_mul t ht' s hs
      rw [Real.dist_eq] at h'
      apply h'.trans
      have h₂ := Real.sqrt_nonneg |t-s|
      have h₃ : |t-s| ≤ 4 * Real.sqrt |t-s| := by
        nlinarith only [h₁,h₂,Real.sq_sqrt (abs_nonneg (t-s))]
      exact (mul_le_mul_of_nonneg_left h₃ C.coe_nonneg).trans_eq (by ring)
    · rw [dist_eq_norm]
      apply (norm_sub_le _ _).trans
      apply (add_le_add (H t ht' x).2.2.1 (H s hs x).2.2.1).trans
      nlinarith only [C.coe_nonneg,mul_le_mul_of_nonneg_left (le_of_not_ge h₁) C.coe_nonneg]
  have hd := whole_gradient_lipschitz (u := u) (v := v) (C := C) (T := T)
    (fun p hp ↦ ⟨(h p hp).1,(h p hp).2.1,(h p hp).2.2.2.2⟩)
  rw [show 4*C+C = 5*C by ring] at hv
  have hl := hv.prodMk hd
  rw [max_self] at hl
  exact hl

end KAWA.Cutoff
