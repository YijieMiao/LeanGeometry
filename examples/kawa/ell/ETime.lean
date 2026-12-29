module

public import SmoothResidual

/-! # A time-linear factor in the parabolic forcing norm -/

public section
noncomputable section
namespace KAWA.Elliptic
open Filter Set LeanGeometry
open scoped Topology Manifold ContDiff NNReal Matrix.Norms.Elementwise
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 480000
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "G" => (chartForcing s e K a)
local notation "D" => (potentialDomain s e K U a)
local notation "P" => ChartPoints s K
local notation "π" => (chartPoint (s := s) (K := K) e)
local notation "T" => (potentialTime (s := s) (e := e) (K := K) (U := U) (α := a))
local notation "τ" => (Subtype.mk 1 (right_mem_Icc.mpr zero_le_one) : ↥J)

private theorem pair_bound {x y c r t A d a : ℝ}
    (ha : 0 < a) (hl : a < 1) (hr : r ∈ J) (ht : t ∈ J)
    (hd : |t-r| ≤ d) (hx : ‖x-y‖ ≤ A * d^(a/2)) (hy : ‖y‖ ≤ A)
    (hc : ‖c‖ ≤ A) :
    ‖t*(x-c) - r*(y-c)‖ ≤ 3*A*d^(a/2) := by
  have hA := (norm_nonneg _).trans hy
  have ht' : ‖t‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg ht.1]; exact ht.2
  have hd' : 0 ≤ d := (abs_nonneg _).trans hd
  have hd1 : |t-r| ≤ 1 := abs_le.mpr
    ⟨by linarith [hr.2,ht.1],by linarith [hr.1,ht.2]⟩
  have hr' : ‖t-r‖ ≤ d^(a/2) := by
    rw [Real.norm_eq_abs]
    rcases (abs_nonneg (t-r)).eq_or_lt with h|h
    · rw [← h]; exact Real.rpow_nonneg hd' _
    apply le_trans _ (Real.rpow_le_rpow h.le hd (half_pos ha).le)
    simpa using Real.rpow_le_rpow_of_exponent_ge h hd1 (show a/2 ≤ 1 by linarith)
  rw [show t*(x-c)-r*(y-c) = t*(x-y) + (t-r)*(y-c) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have h₁ := mul_le_mul ht' hx (norm_nonneg _) zero_le_one
  have h₂ := mul_le_mul hr' ((norm_sub_le y c).trans (add_le_add hy hc))
    (norm_nonneg _) (Real.rpow_nonneg hd' _)
  exact (add_le_add h₁ h₂).trans (by apply le_of_eq; ring)

/-- The difference of two forcing terms related by a time-linear
expression, measured on the full cylinder including the initial slice. -/
theorem time_factor_norm (ha : 0 < a) (hl : a < 1)
    (g b : ↥G) (c : ℝ) (hc : ‖c‖ ≤ ‖g‖)
    (he : ∀ x (t : ↥J), b.val.1 (x,t) = t.val * (g.val.1 (x,t) - c)) :
    ‖b‖ ≤ 3*‖g‖ := by
  have hg := (holderGraph.norm_le_iff g (norm_nonneg _)).mp le_rfl
  apply (holderGraph.norm_le_iff b (mul_nonneg (by norm_num) (norm_nonneg _))).mpr
  constructor
  · rintro ⟨x,t⟩
    rw [he,norm_mul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact (mul_le_mul t.property.2 ((norm_sub_le _ _).trans (add_le_add (hg.1 _) hc))
      (norm_nonneg _) zero_le_one).trans (show 1*(‖g‖+‖g‖) ≤ 3*‖g‖ from (by generalize h : ‖g‖ = z; have hz := (norm_nonneg g).trans h.le; linarith only [hz]))
  rintro ⟨i,p,q⟩
  let d := dist p.val.2 q.val.2 ^ 2 + |p.val.1-q.val.1|
  have hd : |p.val.1-q.val.1| ≤ d := le_add_of_nonneg_left (sq_nonneg _)
  have h0 := (abs_nonneg _).trans hd
  let x : X × ↥J := ((e i).val.symm p.val.2,⟨_,p.property.1⟩)
  let y : X × ↥J := ((e i).val.symm q.val.2,⟨_,q.property.1⟩)
  change ‖(b.val.1 x - b.val.1 y) / d^(a/2)‖ ≤ _
  rw [norm_div,Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
  rcases (Real.rpow_nonneg h0 (a/2)).eq_or_lt with hz|hz
  · rw [← hz,div_zero]; exact mul_nonneg (by norm_num) (norm_nonneg _)
  have h : ‖(g.val.1 x-g.val.1 y) / d^(a/2)‖ ≤ ‖g‖ := hg.2 ⟨i,p,q⟩
  rw [norm_div,Real.norm_of_nonneg hz.le] at h
  rw [div_le_iff₀ hz,show b.val.1 x = _ from he x.1 x.2,
    show b.val.1 y = _ from he y.1 y.2]
  exact pair_bound ha hl q.property.1 p.property.1 hd ((div_le_iff₀ hz).mp h) (hg.1 y) hc

end KAWA.Elliptic
