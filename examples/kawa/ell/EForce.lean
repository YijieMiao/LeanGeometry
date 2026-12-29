module

public import EInverse
import all EInverse
import all EGradient

/-! # Compactness in the full forcing norm from uniform first derivatives -/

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

private theorem uniform_tail {Y : Type*} {f : Y → ℝ} {u : ℕ → Y → ℝ}
    (ht : TendstoUniformly u f atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x, ‖u m x - u n x‖ ≤ ε := by
  obtain ⟨N,h⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.mp ht (ε/2) (half_pos hε))
  refine ⟨N,fun m hm n hn x ↦ ?_⟩
  rw [← dist_eq_norm]
  exact (dist_triangle_left _ _ (f x)).trans (by
    exact (add_le_add (h m hm x).le (h n hn x).le).trans (add_halves ε).le)

private theorem spatial_diff {δ C : ℝ} (hδ : 0 < δ)
    (i : ↥s) (u : ℕ → X → ℝ)
    (hu : ∀ j, ∀ z ∈ U i, DifferentiableAt ℝ (u j ∘ (e i).val.symm) z ∧
      ‖fderiv ℝ (u j ∘ (e i).val.symm) z‖ ≤ C)
    (j l : ℕ) {y z : V} (hb : Metric.closedBall z δ ⊆ U i) (hd : dist y z ≤ δ) :
    ‖(u j ((e i).val.symm y) - u l ((e i).val.symm y)) -
      (u j ((e i).val.symm z) - u l ((e i).val.symm z))‖ ≤ (C+C)*dist y z := by
  have h (m : ℕ) : ‖u m ((e i).val.symm y) - u m ((e i).val.symm z)‖ ≤ C*dist y z := by
    rw [dist_eq_norm]
    exact (convex_closedBall z δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := u m ∘ (e i).val.symm) (fun x hx ↦ (hu m x (hb hx)).1)
      (fun x hx ↦ (hu m x (hb hx)).2) (Metric.mem_closedBall_self hδ.le)
      (Metric.mem_closedBall.mpr hd)
  rw [sub_sub_sub_comm,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h j) (h l))

/-- With derivatives bounded on slightly larger charts, uniform
convergence implies Cauchy convergence in the full exponent a. -/
theorem forcing_cauchy (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hK : ∀ i, IsCompact (K i)) (ha : 0 < a) (hl : a < 1)
    (u : ℕ → X → ℝ) (g : ℕ → ↥G) (hg : ∀ j x t, (g j).val.1 (x,t) = u j x)
    (hu : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ∀ z ∈ U i,
      DifferentiableAt ℝ (u j ∘ (e i).val.symm) z ∧
      ‖fderiv ℝ (u j ∘ (e i).val.symm) z‖ ≤ C)
    {f : X → ℝ} (ht : TendstoUniformly u f atTop) : CauchySeq g := by
  choose A hA h using hu
  let C := 1 + ∑ i ∈ s, A i
  have hc : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ hA i)
  have hc' (i : ↥s) : A i ≤ C := (Finset.single_le_sum
    (f := A) (fun j _ ↦ hA j) i.property).trans (le_add_of_nonneg_left zero_le_one)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let b := (ε/3)/(C+C)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨δ,hδ,hδ',hm⟩ := uniform_margin (s := s) ho hk hK hb hl
  let B := 1+2/δ^a
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hB' := zero_lt_one.trans_le hB
  let M := (ε/3)/B
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨N,hN⟩ := uniform_tail ht hM
  refine ⟨N,fun j hj l hl' ↦ ?_⟩
  let w := fun x ↦ u j x-u l x
  have hw (x) : ‖w x‖ ≤ M := hN j hj l hl' x
  have he (x t) : (g j - g l).val.1 (x,t) = w x :=
    congrArg₂ (· - ·) (hg j x t) (hg l x t)
  have h₁ : b*(C+C) = ε/3 := div_mul_cancel₀ _ (by positivity)
  have h₂ : B*M = ε/3 := mul_div_cancel₀ _ hB'.ne'
  have h₃ : M ≤ b*(C+C)+B*M := (le_mul_of_one_le_left hM.le hB).trans
    (le_add_of_nonneg_left (by positivity))
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (bound_of_slice _ w he _ (hM.le.trans h₃)
    (fun x ↦ (hw x).trans h₃) ?_) (by rw [h₁,h₂]; linarith)
  intro i y _ z hz d hd
  have hpow : dist y z ^ a ≤ d^(a/2) := by
    have h' := Real.rpow_le_rpow (sq_nonneg _) hd (half_pos ha).le
    rwa [← Real.rpow_natCast_mul (dist_nonneg (x := y) (y := z)), Nat.cast_ofNat,
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h'
  exact interpolate (by positivity) hM.le dist_nonneg hδ hb ha hδ' hl hpow
    ((norm_sub_le _ _).trans (add_le_add (hw _) (hw _)))
    (spatial_diff (e := e) (U := U) hδ i u (fun m x hx ↦
      ⟨(h i m x hx).1, (h i m x hx).2.trans (hc' i)⟩) j l (hm i i.property z hz))

end KAWA.Elliptic
