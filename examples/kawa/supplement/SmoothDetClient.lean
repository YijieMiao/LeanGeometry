module

public import SmoothDet
import Mathlib.Util.AssertNoSorry

/-!
# Test of smooth log determinant ratios

The full-type check adapts `test/LeanGeometryTests/ParabolicLinearization.lean`.
The second call takes a smooth parameterized perturbation and computes
the derivative of the resulting field in the Hölder graph norm.
-/

public section
namespace LeanGeometry.holderGraph
open Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {P Q : Type*} {a b : Q → P} {d : Q → ℝ} {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "G" => (holderGraph a b d)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

example (A : P → M) (B : P → E →L[ℝ] M)
    {c : ℝ} (hc : 0 < c) (h : ∀ p, c ≤ (A p).det.re) (hi : ∀ p, (A p).det.im = 0)
    (hA : ∀ i j, ∃ u v : G, ∀ p, u.val.1 p = (A p i j).re ∧ v.val.1 p = (A p i j).im)
    (hB : ∀ i j, ∃ L R : E →L[ℝ] G, ∀ w p,
      (L w).val.1 p = (B p w i j).re ∧ (R w).val.1 p = (B p w i j).im) :
    ∃ (F : E → G) (D : E →L[ℝ] G), ContDiffAt ℝ ∞ F 0 ∧ HasStrictFDerivAt F D 0 ∧
      (∀ w p, (D w).val.1 p = ((A p)⁻¹ * B p w).trace.re) ∧
      ∀ᶠ w in 𝓝 0, ∀ p, 0 < (A p + B p w).det.re ∧
        (F w).val.1 p = Real.log ((A p + B p w).det.re / (A p).det.re) :=
  exists_smooth_log_det_ratio A B hc h hi hA hB

/-- Pull the graph-valued logarithmic determinant back along an arbitrary
smooth family of perturbations, with its precise directional derivative. -/
theorem exists_smooth_log_det_family
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : P → M) (B : P → E →L[ℝ] M)
    {c : ℝ} (hc : 0 < c) (h : ∀ p, c ≤ (A p).det.re) (hi : ∀ p, (A p).det.im = 0)
    (hA : ∀ i j, ∃ u v : G, ∀ p, u.val.1 p = (A p i j).re ∧ v.val.1 p = (A p i j).im)
    (hB : ∀ i j, ∃ L R : E →L[ℝ] G, ∀ w p,
      (L w).val.1 p = (B p w i j).re ∧ (R w).val.1 p = (B p w i j).im)
    (z : Z) (u : Z → E) (hu : ContDiffAt ℝ ∞ u z) (hu0 : u z = 0) :
    ∃ F : Z → G, F z = 0 ∧ ContDiffAt ℝ ∞ F z ∧
      (∀ v p, (fderiv ℝ F z v).val.1 p = ((A p)⁻¹ * B p (fderiv ℝ u z v)).trace.re) ∧
      ∀ᶠ w in 𝓝 z, ∀ p, 0 < (A p + B p (u w)).det.re ∧
        (F w).val.1 p = Real.log ((A p + B p (u w)).det.re / (A p).det.re) := by
  obtain ⟨F,D,hs,hd,hD,hr⟩ := exists_smooth_log_det_ratio A B hc h hi hA hB
  have hs' : ContDiffAt ℝ ∞ F (u z) := by rw [hu0]; exact hs
  have hd' : HasStrictFDerivAt F D (u z) := by rw [hu0]; exact hd
  have hm : Tendsto u (𝓝 z) (𝓝 0) := by rw [← hu0]; exact hu.continuousAt
  refine ⟨F ∘ u,?_,hs'.comp z hu,?_,hm.eventually hr⟩
  · rw [Function.comp_apply,hu0]
    refine ext fun p ↦ ?_
    rw [(hr.self_of_nhds p).2,map_zero,add_zero,div_self (hc.trans_le (h p)).ne',Real.log_one]
    rfl
  intro v p
  rw [(hd'.hasFDerivAt.comp z (hu.differentiableAt (by simp)).hasFDerivAt).fderiv]
  exact hD _ p

assert_no_sorry exists_smooth_log_det_ratio
assert_no_sorry exists_smooth_log_det_family
#print axioms exists_smooth_log_det_ratio
#print axioms exists_smooth_log_det_family

end LeanGeometry.holderGraph
