module

public import MProbe
import Mathlib.Tactic.Ring

/-!
# Polarization of directional tests for real (1,1)-forms

The diagonal test on `(v, iv)` determines evaluation on any pair of
tangent vectors by polarization with `v + iw`.
-/

public section
noncomputable section
namespace KAWA.Mass
open Matrix Complex
open scoped Manifold ContDiff Distributions

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

private theorem polarized_value (e : Chart n X) (v w : V) (a : ↥(closedForms n X))
    {z : V} (hz : z ∈ e.val.target) :
    a.val e z ![v + I • w, I • (v + I • w)] =
      a.val e z ![v, I • v] + a.val e z ![w, I • w] - 2 * a.val e z ![v, w] := by
  have hs := star_hermitian_pairing (metricMatrix_isHermitian a e hz) v w
  rw [metricMatrix_eval a e hz, mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im,
    star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, ← hs]
  simp only [metricMatrix_eval a e hz, mulVec_smul, dotProduct_smul, smul_eq_mul,
    Complex.star_def, conj_I, neg_mul, I_mul_re, I_mul_im, add_re, neg_re, conj_im]
  ring

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]

/-- A linear combination of three directional tests evaluates a form on `(v, w)`. -/
@[expose] def probePair (e : Chart n X) (v w : V) :
    𝓓(⟨e.val.target, e.val.open_target⟩, ℝ) →ₗ[ℝ] Test n X :=
  (1 / 2 : ℝ) • (probe e v + probe e w - probe e (v + I • w))

private theorem probePair_eval (e : Chart n X) (v w : V)
    (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ)) (a : ↥(closedForms n X)) (x : X) :
    probePair e v w φ a x =
      (1 / 2 : ℝ) * (probe e v φ a x + probe e w φ a x - probe e (v + I • w) φ a x) := rfl

theorem probePair_apply (e : Chart n X) (v w : V)
    (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ)) (a : ↥(closedForms n X))
    {x : X} (hx : x ∈ e.val.source) :
    probePair e v w φ a x = φ (e.val x) * a.val e (e.val x) ![v, w] := by
  rw [probePair_eval, probe_apply e v φ a hx, probe_apply e w φ a hx,
    probe_apply e _ φ a hx, polarized_value e v w a (e.val.map_source hx)]
  ring

theorem probePair_eq_zero (e : Chart n X) (v w : V)
    (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ)) (a : ↥(closedForms n X))
    {x : X} (hx : x ∉ e.val.source) :
    probePair e v w φ a x = 0 := by
  rw [probePair_eval, probe_eq_zero e v φ a hx, probe_eq_zero e w φ a hx,
    probe_eq_zero e _ φ a hx, add_zero, sub_zero, mul_zero]

theorem probePair_apply_symm (e : Chart n X) (v w : V)
    (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ)) (a : ↥(closedForms n X))
    {z : V} (hz : z ∈ e.val.target) :
    probePair e v w φ a (e.val.symm z) = φ z * a.val e z ![v, w] := by
  rw [probePair_apply e v w φ a (e.val.map_target hz), e.val.right_inv hz]

/-- Simultaneous rotation of both entries preserves a real (1,1)-form. -/
theorem probePair_I_smul (e : Chart n X) (v w : V) :
    probePair e (I • v) (I • w) = probePair e v w := by
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun a ↦ ContMDiffMap.ext fun x ↦ ?_
  by_cases hx : x ∈ e.val.source
  · have hz := e.val.map_source hx
    rw [probePair_apply e _ _ φ a hx, probePair_apply e v w φ a hx,
      metricMatrix_eval a e hz, metricMatrix_eval a e hz, star_smul, mulVec_smul,
      smul_dotProduct, dotProduct_smul, Complex.star_def, conj_I, smul_smul,
      neg_mul, I_mul_I, neg_neg, one_smul]
  · rw [probePair_eq_zero e _ _ φ a hx, probePair_eq_zero e v w φ a hx]

end KAWA.Mass
