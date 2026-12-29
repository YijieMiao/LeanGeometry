module

public import LeanGeometry.KahlerRicciFlow.CurvatureContractionBound
import all LeanGeometry.KahlerRicciFlow.CurvatureContractionBound
import all LeanGeometry.KahlerRicciFlow.CalabiDerivative
import Mathlib.Tactic.Linarith

/-! # Controlling the Ricci terms in the elliptic Calabi identity -/

public section
noncomputable section
namespace KAWA.Elliptic
open Matrix
open scoped Matrix.Norms.Elementwise
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 2048
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Tns" => (Fin n → Mat)

private theorem mixed_le {U W G : Mat} {D E : Tns} {u w g d e : ℝ}
    (hU : ‖U‖ ≤ u) (hW : ‖W‖ ≤ w) (hG : ‖G‖ ≤ g)
    (hD : ‖D‖ ≤ d) (hE : ‖E‖ ≤ e) :
    ‖calabiContraction U W G D E‖ ≤ (n:ℝ)^6 * u*w*g*d*e := by
  have ht (k l : Fin n) :
      ‖(W * ((E l)ᴴ * G * D k)).trace‖ ≤
        n * (n * (w * (n * (n * (e * g) * d)))) := by
    have hc : ‖(E l)ᴴ‖ ≤ e := by
      rw [Matrix.norm_conjTranspose]
      exact (norm_le_pi_norm E l).trans hE
    exact trace_le_of_bound (matrix_product_le hW (matrix_product_le
      (matrix_product_le hc hG) ((norm_le_pi_norm D k).trans hD)))
  have h : ‖calabiContraction U W G D E‖ ≤
      n * (n * (u * (n * (n * (w * (n * (n * (e * g) * d))))))) := by
    unfold calabiContraction
    refine sum_bound fun k ↦ sum_bound fun l ↦ ?_
    rw [norm_mul]
    exact mul_le_mul ((Matrix.norm_apply_le_norm U).trans hU) (ht k l)
      (norm_nonneg _) ((norm_nonneg _).trans hU)
  exact h.trans (le_of_eq (by ring))

variable (n)

/-- For bounded matrices and bounded first derivatives of Ricci, the
five signed terms grow at most quadratically in the connection size. -/
theorem ricci_terms_lower {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G Q R : Mat) (D Γ J : Tns) (s : ℝ),
      ‖G‖ ≤ M → ‖Q‖ ≤ M → ‖R‖ ≤ M → ‖Γ‖ ≤ M → ‖J‖ ≤ M →
      1 ≤ s → ‖D‖ ≤ M*s →
      let d := fun k ↦ Q * (R * (D k + Γ k) - J k);
      -(C * s^2) ≤ (calabiContraction (Q*R*Q) Q G D D + calabiContraction Q (Q*R*Q) G D D +
        calabiContraction Q Q (-R) D D + calabiContraction Q Q G d D +
        calabiContraction Q Q G D d).re := by
  let P := (n:ℝ)*(n*(M*M)*M)
  let Z := (n:ℝ)*(M*(n*(M*(M+M)) + M))
  let C := 1 + (n:ℝ)^6*(2*P*M^4 + M^5 + 2*M^4*Z)
  have hC : 0 < C := by unfold C P Z; positivity
  refine ⟨C,hC,?_⟩
  intro G Q R D Γ J s hG hQ hR hΓ hJ hs hD d
  have hm := hM.le
  have hs' := zero_lt_one.trans_le hs
  have hq : ‖Q*R*Q‖ ≤ P := matrix_product_le (matrix_product_le hQ hR) hQ
  have hd : ‖d‖ ≤ Z*s := by
    have hz : 0 ≤ Z*s := by unfold Z; positivity
    apply (pi_norm_le_iff_of_nonneg hz).mpr
    intro k
    have hΓ' := (norm_le_pi_norm Γ k).trans (hΓ.trans (le_mul_of_one_le_right hm hs))
    have hJ' := (norm_le_pi_norm J k).trans (hJ.trans (le_mul_of_one_le_right hm hs))
    have h := (norm_add_le _ _).trans (add_le_add ((norm_le_pi_norm D k).trans hD) hΓ')
    exact (matrix_product_le hQ ((norm_sub_le _ _).trans (add_le_add
      (matrix_product_le hR h) hJ'))).trans (le_of_eq (by unfold Z; ring))
  have hr : ‖-R‖ ≤ M := (norm_neg _).trans_le hR
  have h₁ := (norm_add_le _ _).trans (add_le_add (mixed_le hq hQ hG hD hD)
    (mixed_le hQ hq hG hD hD))
  have h₂ := (norm_add_le _ _).trans (add_le_add h₁ (mixed_le hQ hQ hr hD hD))
  have h₃ := (norm_add_le _ _).trans (add_le_add h₂ (mixed_le hQ hQ hG hd hD))
  have h₄ := (norm_add_le _ _).trans (add_le_add h₃ (mixed_le hQ hQ hG hD hd))
  apply neg_le.mp
  refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (h₄.trans ?_))
  unfold C
  linarith only [sq_nonneg s]

end KAWA.Elliptic
