module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Linarith

/-!
# Real covariant derivatives of arbitrary order in one chart

The local tensor operation needed for Tosatti, KAWA notes v5, Theorem
3.11, p. 23, following the coordinate estimates of Sherman and Weinkove,
arXiv:1107.1853, Corollary 1.2 and Section 5. The Christoffel field
belongs to a fixed background connection. No symmetry of the tensor or
of the connection is used. The newest differentiation index comes first.

This module concerns the conversion from ordinary derivatives to
covariant derivatives. Estimates on ordinary derivatives of a flow
are a separate analytic issue.
-/

public section
noncomputable section
namespace KAWA.RealChart
open Set Function
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} {U K : Set E}

local notation "Ten(" n ")" => (E [×n]→L[ℝ] ℝ)
local notation "EndE" => (E →L[ℝ] E)
local notation "Conn" => (E →L[ℝ] EndE)

/-- The covariant slot correction linear in the Christoffel symbol and
in the tensor. It is obtained by differentiating simultaneous composition
in all slots at the identity. -/
@[expose] def connectionAction (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E [×m]→L[ℝ] ℝ) →L[ℝ]
      E →L[ℝ] (E [×m]→L[ℝ] ℝ) :=
  let T := E [×m]→L[ℝ] ℝ
  let F := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin m ↦ E) (fun _ : Fin m ↦ E) ℝ
  let L := (F.linearDeriv (fun _ ↦ ContinuousLinearMap.id ℝ E)).comp
    (ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ (E →L[ℝ] E))
  (ContinuousLinearMap.flipₗᵢ ℝ E T T).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (T →L[ℝ] T) L)

/-- Every slot appears once, with the incoming derivative direction
as the first argument of the Christoffel symbol. -/
theorem connectionAction_apply (A : Conn) (T : Ten(m)) (v : E) (w : Fin m → E) :
    connectionAction E m A T v w = ∑ j, T (update w j (A v (w j))) := by
  let F := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin m ↦ E) (fun _ : Fin m ↦ E) ℝ
  let L := fun _ : Fin m ↦ ContinuousLinearMap.id ℝ E
  change F.linearDeriv L (fun _ ↦ A v) T w = _
  rw [ContinuousMultilinearMap.linearDeriv_apply,sum_apply,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change T (fun j ↦ update L i (A v) j (w j)) = _
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h,L]

/-- Coordinate expression for the covariant derivative of a real
covariant tensor field on an open subset of the model vector space. -/
@[expose] def covariantDeriv (Γ : E → Conn) (T : E → Ten(m)) : E → Ten(m + 1) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) ↦ E) ℝ).symm ∘
    (fderiv ℝ T - fun x ↦ connectionAction E m (Γ x) (T x))

/-- The real coordinate formula in an arbitrary tuple of directions. -/
theorem covariantDeriv_apply (Γ : E → Conn) (T : E → Ten(m))
    (x v : E) (w : Fin m → E) :
    covariantDeriv Γ T x (Fin.cons v w) =
      fderiv ℝ T x v w - ∑ j, T x (update w j (Γ x v (w j))) := by
  simp only [covariantDeriv,comp_apply,continuousMultilinearCurryLeftEquiv_symm_apply,
    Fin.cons_zero,Fin.tail_cons,Pi.sub_apply,sub_apply,connectionAction_apply]

/-- The full iterated real covariant derivative. New steps act on the
already differentiated tensor, so its derivative slots also contribute. -/
@[expose] def covariantJet (Γ : E → Conn) (T : E → Ten(m)) :
    (k : ℕ) → E → Ten(m + k)
  | 0 => T
  | k+1 => covariantDeriv Γ (covariantJet Γ T k)

theorem covariantJet_zero (Γ : E → Conn) (T : E → Ten(m)) :
    covariantJet Γ T 0 = T := rfl

/-- Explicit recurrence with all m+k lower indices, at every order k. -/
theorem covariantJet_succ_apply (Γ : E → Conn) (T : E → Ten(m))
    (k : ℕ) (x v : E) (w : Fin (m+k) → E) :
    covariantJet Γ T (k+1) x (Fin.cons v w) =
      fderiv ℝ (covariantJet Γ T k) x v w -
        ∑ j, covariantJet Γ T k x (update w j (Γ x v (w j))) :=
  covariantDeriv_apply Γ (covariantJet Γ T k) x v w

variable {Γ : E → E →L[ℝ] E →L[ℝ] E} {T : E → E [×m]→L[ℝ] ℝ}

/-- Smoothness of all uncontracted real covariant derivatives. -/
theorem contDiffOn_covariantJet (ho : IsOpen U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hT : ContDiffOn ℝ ∞ T U) (k : ℕ) :
    ContDiffOn ℝ ∞ (covariantJet Γ T k) U := by
  induction k with
  | zero => exact hT
  | succ k ih =>
    have hc := ((connectionAction E (m+k)).contDiff.comp_contDiffOn hΓ).clm_apply ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+k+1) ↦ E) ℝ).symm.contDiff
      |>.comp_contDiffOn ((ih.fderiv_of_isOpen ho (by simp)).sub hc)

private theorem deriv_bounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (ho : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (i : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ D := by
  have hd := hf.continuousOn_iteratedFDerivWithin (m := i) (by simp) ho.uniqueDiffOn
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn (hd.mono hs)
  refine ⟨max D 0, le_max_right _ _, fun x hx ↦ ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen i ho (hs hx)]
  exact le_max_of_le_left (hD x hx)

private theorem product_bound {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E → F} (ho : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (A : F →L[ℝ] G →L[ℝ] H) (j : ℕ) (c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ g : E → G, ContDiffOn ℝ ∞ g U → ∀ x ∈ K, ∀ B : ℝ,
      (∀ i ≤ j, ‖iteratedFDeriv ℝ i g x‖ ≤ c i * B) →
      ‖iteratedFDeriv ℝ j (fun y ↦ A (f y) (g y)) x‖ ≤ D * B := by
  choose d hd using deriv_bounds ho hk hs hf
  let L := fun i ↦ (j.choose i : ℝ) * d i * c (j-i)
  have hL (i : ℕ) : 0 ≤ L i :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hd i).1) (hc _)
  refine ⟨‖A‖ * ∑ i ∈ Finset.range (j+1), L i, mul_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ hL i), ?_⟩
  intro g hg x hx B hb
  have h := A.norm_iteratedFDerivWithin_le_of_bilinear hf hg ho.uniqueDiffOn (hs hx)
    (n := j) (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ ho (hs hx)] at h
  apply h.trans
  rw [mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  dsimp only [L]
  rw [mul_assoc _ (c (j-i)) B]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((hd i).2 x hx) (Nat.cast_nonneg _))
    (hb (j-i) (Nat.sub_le _ _)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hd i).1)

/-- For a fixed order k, each ordinary derivative of order j of the
k-th covariant derivative is controlled by ordinary derivatives through
order k+j at that same point. The constant works simultaneously over
the compact subset and for every smooth field. -/
theorem exists_covariantJet_derivative_bound (ho : IsOpen U) (hk : IsCompact K)
    (hs : K ⊆ U) (hΓ : ContDiffOn ℝ ∞ Γ U) (m k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : E → Ten(m), ContDiffOn ℝ ∞ T U →
      ∀ x ∈ K, ∀ B : ℝ, 0 ≤ B → (∀ i ≤ k+j, ‖iteratedFDeriv ℝ i T x‖ ≤ B) →
      ‖iteratedFDeriv ℝ j (covariantJet Γ T k) x‖ ≤ C * B := by
  induction k generalizing j with
  | zero =>
    refine ⟨1,zero_le_one,?_⟩
    intro T _ x _ B _ h
    rw [one_mul,covariantJet_zero]
    exact h _ (by omega)
  | succ k ih =>
    choose c hc using ih
    let A := connectionAction E (m+k)
    obtain ⟨D,hD,h⟩ := product_bound ho hk hs hΓ A j c (fun i ↦ (hc i).1)
    refine ⟨c (j+1) + D,add_nonneg (hc _).1 hD,?_⟩
    intro T hT x hx B hB hb
    let g := covariantJet Γ T k
    let f := fun y ↦ A (Γ y) (g y)
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+k+1) ↦ E) ℝ).symm
    have hg : ContDiffOn ℝ ∞ g U := contDiffOn_covariantJet ho hΓ hT k
    have hf : ContDiffOn ℝ ∞ f U := (A.contDiff.comp_contDiffOn hΓ).clm_apply hg
    have h₁ : ContDiffAt ℝ j (fderiv ℝ g) x :=
      (hg.fderiv_of_isOpen ho (m := j) (by simp)).contDiffAt (ho.mem_nhds (hs hx))
    have h₂ : ContDiffAt ℝ j f x := (hf.contDiffAt (ho.mem_nhds (hs hx))).of_le (by simp)
    have hi (i : ℕ) (hi : i ≤ j+1) : ‖iteratedFDeriv ℝ i g x‖ ≤ c i * B :=
      (hc i).2 T hT x hx B hB (fun l hl ↦ hb l (by omega))
    change ‖iteratedFDeriv ℝ j (L ∘ (fderiv ℝ g - f)) x‖ ≤ _
    rw [L.norm_iteratedFDeriv_comp_left,iteratedFDeriv_sub_apply h₁ h₂,add_mul]
    apply (norm_sub_le _ _).trans
    rw [norm_iteratedFDeriv_fderiv]
    exact add_le_add (hi _ le_rfl) (h g hg x hx B fun i h' ↦ hi i (by omega))

/-- Simultaneous untraced real tensor bound from order zero through k.
All bounds are independent of the tensor, time and any flow lifetime. -/
theorem exists_covariantJet_bound (ho : IsOpen U) (hk : IsCompact K)
    (hs : K ⊆ U) (hΓ : ContDiffOn ℝ ∞ Γ U) (m k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : E → Ten(m), ContDiffOn ℝ ∞ T U →
      ∀ x ∈ K, ∀ B : ℝ, 0 ≤ B → (∀ i ≤ k, ‖iteratedFDeriv ℝ i T x‖ ≤ B) →
      ∀ j ≤ k, ‖covariantJet Γ T j x‖ ≤ C * B := by
  choose c hc using fun j ↦ exists_covariantJet_derivative_bound ho hk hs hΓ m j 0
  refine ⟨∑ j ∈ Finset.range (k+1), c j, Finset.sum_nonneg fun j _ ↦ (hc j).1,?_⟩
  intro T hT x hx B hB hb j hj
  have h := (hc j).2 T hT x hx B hB (fun i hi ↦ hb i (by omega))
  rw [norm_iteratedFDeriv_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := c) (fun i _ ↦ (hc i).1) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    hB)

end KAWA.RealChart
