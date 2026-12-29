module

public import SmoothLog
public import LeanGeometry.Analysis.PDE.HolderDet
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import all LeanGeometry.Analysis.PDE.HolderDet
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth logarithmic determinant in the Hölder graph norm

The polynomial construction adapts `LeanGeometry.Analysis.PDE.HolderDet`.
Pointwise multiplication lifts to a continuous bilinear map, so the
determinant polynomial is smooth in the graph norm. Its strict derivative
is then available from smoothness, and the same pointwise Jacobi identity
identifies the derivative after composition with the smooth logarithm.
-/

public section
namespace LeanGeometry.holderGraph
open Filter
open scoped Topology ContDiff
noncomputable section

variable {P Q : Type*} {a b : Q → P} {d : Q → ℝ} {n : ℕ}
local notation "G" => (holderGraph a b d)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

namespace SmoothPolynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (a b d) (x : E)

private def SmoothLift (f : E → P → ℝ) : Prop :=
  ∃ F : E → G, ContDiffAt ℝ ∞ F x ∧
    ∀ y p, (F y).val.1 p = f y p

private def SmoothLiftC (f : E → P → ℂ) : Prop :=
  SmoothLift a b d x (fun y p ↦ (f y p).re) ∧ SmoothLift a b d x (fun y p ↦ (f y p).im)

private theorem lift_const (r : ℝ) : SmoothLift a b d x (fun _ _ ↦ r) := by
  obtain ⟨v,hv⟩ := exists_of_bound (a := a) (b := b) (d := d)
    (fun _ ↦ r) (C := ‖r‖) (fun _ ↦ le_rfl) (fun _ ↦ by simp)
  exact ⟨fun _ ↦ v,contDiffAt_const,fun _ ↦ hv⟩

private theorem liftC_const (r : ℂ) : SmoothLiftC a b d x (fun _ _ ↦ r) :=
  ⟨lift_const _ _ _ _ _,lift_const _ _ _ _ _⟩

variable {a b d x} {f g : E → P → ℝ} {u v : E → P → ℂ}

private theorem SmoothLift.add (hf : SmoothLift a b d x f) (hg : SmoothLift a b d x g) :
    SmoothLift a b d x (fun y p ↦ f y p + g y p) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨H,hH,hg⟩ := hg
  exact ⟨_,hF.add hH,fun y p ↦ congrArg₂ (· + ·) (hf y p) (hg y p)⟩

private theorem SmoothLift.sub (hf : SmoothLift a b d x f) (hg : SmoothLift a b d x g) :
    SmoothLift a b d x (fun y p ↦ f y p - g y p) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨H,hH,hg⟩ := hg
  exact ⟨_,hF.sub hH,fun y p ↦ congrArg₂ (· - ·) (hf y p) (hg y p)⟩

private theorem SmoothLift.mul (hf : SmoothLift a b d x f) (hg : SmoothLift a b d x g) :
    SmoothLift a b d x (fun y p ↦ f y p * g y p) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨H,hH,hg⟩ := hg
  refine ⟨fun y ↦ mulCLM (F y) (H y),?_,?_⟩
  · exact ((mulCLM (a := a) (b := b) (d := d)).contDiff.contDiffAt.comp x hF).clm_apply hH
  intro y p
  exact (mulCLM_apply (F y) (H y) p).trans (congrArg₂ (· * ·) (hf y p) (hg y p))

private theorem SmoothLiftC.mul (hu : SmoothLiftC a b d x u) (hv : SmoothLiftC a b d x v) :
    SmoothLiftC a b d x (fun y p ↦ u y p * v y p) := by
  simp only [SmoothLiftC, Complex.mul_re, Complex.mul_im]
  exact ⟨(hu.1.mul hv.1).sub (hu.2.mul hv.2), (hu.1.mul hv.2).add (hu.2.mul hv.1)⟩

private theorem liftC_prod {ι : Type*} (s : Finset ι) (f : ι → E → P → ℂ)
    (h : ∀ i, SmoothLiftC a b d x (f i)) : SmoothLiftC a b d x (fun y p ↦ ∏ i ∈ s, f i y p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact liftC_const _ _ _ _ _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

private theorem liftC_sum {ι : Type*} (s : Finset ι) (f : ι → E → P → ℂ)
    (h : ∀ i, SmoothLiftC a b d x (f i)) : SmoothLiftC a b d x (fun y p ↦ ∑ i ∈ s, f i y p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact liftC_const _ _ _ _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨(h i).1.add ih.1, (h i).2.add ih.2⟩

private theorem det_lift (A : E → P → M)
    (h : ∀ i j, SmoothLiftC a b d x (fun y p ↦ A y p i j)) :
    SmoothLift a b d x (fun y p ↦ (A y p).det.re) := by
  suffices hh : SmoothLiftC a b d x (fun y p ↦ (A y p).det) from hh.1
  simp only [Matrix.det_apply']
  apply liftC_sum
  intro σ
  exact (liftC_const _ _ _ _ _).mul (liftC_prod _ _ fun i ↦ h (σ i) i)

end SmoothPolynomial

open scoped Matrix.Norms.Elementwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smoothness and strict linearization of the log determinant ratio on Hölder matrix
fields. The real and imaginary entries of the affine variation are bounded
linear maps into the graph space. The base determinant is real and bounded
away from zero. The derivative is the real trace of the inverse times the
variation, simultaneously at every point. -/
theorem exists_smooth_log_det_ratio (A : P → M) (B : P → E →L[ℝ] M)
    {c : ℝ} (hc : 0 < c) (h : ∀ p, c ≤ (A p).det.re) (hi : ∀ p, (A p).det.im = 0)
    (hA : ∀ i j, ∃ u v : G, ∀ p, u.val.1 p = (A p i j).re ∧ v.val.1 p = (A p i j).im)
    (hB : ∀ i j, ∃ L R : E →L[ℝ] G, ∀ w p,
      (L w).val.1 p = (B p w i j).re ∧ (R w).val.1 p = (B p w i j).im) :
    ∃ (F : E → G) (D : E →L[ℝ] G), ContDiffAt ℝ ∞ F 0 ∧ HasStrictFDerivAt F D 0 ∧
      (∀ w p, (D w).val.1 p = ((A p)⁻¹ * B p w).trace.re) ∧
      ∀ᶠ w in 𝓝 0, ∀ p, 0 < (A p + B p w).det.re ∧
        (F w).val.1 p = Real.log ((A p + B p w).det.re / (A p).det.re) := by
  have hm (i j : Fin n) : SmoothPolynomial.SmoothLiftC a b d (0 : E) (fun w p ↦ (A p + B p w) i j) := by
    obtain ⟨u,v,hv⟩ := hA i j
    obtain ⟨L,R,hr⟩ := hB i j
    refine ⟨⟨fun w ↦ u + L w,contDiffAt_const.add L.contDiff.contDiffAt,?_⟩,
      ⟨fun w ↦ v + R w,contDiffAt_const.add R.contDiff.contDiffAt,?_⟩⟩
    · intro w p
      change u.val.1 p + (L w).val.1 p = _
      simp only [(hv p).1,(hr w p).1, Matrix.add_apply, Complex.add_re]
    · intro w p
      change v.val.1 p + (R w).val.1 p = _
      simp only [(hv p).2,(hr w p).2, Matrix.add_apply, Complex.add_im]
  obtain ⟨F,hs,hF⟩ := SmoothPolynomial.det_lift (fun w p ↦ A p + B p w) hm
  let D := fderiv ℝ F 0
  have hd : HasStrictFDerivAt F D 0 := hs.hasStrictFDerivAt_fderiv (by simp)
  have hz (p : P) : (F 0).val.1 p = (A p).det.re := by simp only [hF,map_zero,add_zero]
  obtain ⟨g,T,ht,hg,hT,hv⟩ := exists_smooth_log_ratio (F 0) hc (fun p ↦ (h p).trans_eq (hz p).symm)
  refine ⟨_,_,ht.comp 0 hs,hg.comp 0 hd,?_,?_⟩
  · intro w p
    refine (hT (D w) p).trans ?_
    rw [hz]
    exact det_direction (A p) (B p) (hc.trans_le (h p)) (hi p) hd p (fun v ↦ hF v p) w
  filter_upwards [hd.continuousAt.eventually hv] with w hw
  intro p
  have he := hw p
  rw [hz,hF] at he
  exact he

end
end LeanGeometry.holderGraph
