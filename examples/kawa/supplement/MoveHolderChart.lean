module

public import MoveHolder
public import LeanGeometry.KahlerRicciFlow.MetricLinearization

/-!
# Continuous pullback in the parabolic chart graphs

A uniformly Lipschitz spatial deformation tending uniformly to the identity
acts continuously at every strictly lower exponent. This includes non-affine
changes of variables and time-dependent fields on the closed unit interval.
-/

public section
namespace KAWA
open Filter Set LeanGeometry
open scoped Topology NNReal

set_option maxHeartbeats 1600000
set_option Elab.async false

variable {n : ℕ} {X A : Type*} {s : Finset X} {K D : X → Set (Fin n → ℂ)}
  {α β : ℝ}
local notation "J" => Icc (0 : ℝ) 1
local notation "P" => ChartPoints s D

private theorem chart_bound (u : ↥(chartPieces s K α)) (i : ↥s) (p q : J ×ˢ K i) :
    ‖u.val.1 ⟨i,p⟩ - u.val.1 ⟨i,q⟩‖ ≤ ‖u‖ *
      (dist p.val.2 q.val.2 ^ 2 + |p.val.1 - q.val.1|) ^ (α / 2) := by
  have ht := sq_nonneg (dist p.val.2 q.val.2)
  have hs := abs_nonneg (p.val.1 - q.val.1)
  rcases (add_nonneg ht hs).eq_or_lt with he | hh
  · have hx : p.val.2 = q.val.2 :=
      dist_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hy : p.val.1 = q.val.1 :=
      sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
    have h : p = q := Subtype.ext (Prod.ext hy hx)
    rw [h, sub_self, norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have h := ((holderGraph.norm_le_iff u (norm_nonneg _)).mp le_rfl).2 ⟨i,p,q⟩
  change ‖(u.val.1 ⟨i,p⟩ - u.val.1 ⟨i,q⟩) /
    (dist p.val.2 q.val.2 ^ 2 + |p.val.1 - q.val.1|) ^ (α / 2)‖ ≤ ‖u‖ at h
  rw [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg hh.le _)] at h
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hh _)).mp h

private theorem distance_scale {L : ℝ≥0} {x y r : ℝ}
    (hx : 0 ≤ x) (hr : 0 ≤ r) (h : x ≤ L * y) :
    x ^ 2 + r ≤ (1 + (L : ℝ) ^ 2) * (y ^ 2 + r) := by
  have ht := pow_le_pow_left₀ hx h 2
  rw [mul_pow] at ht
  nlinarith only [ht, sq_nonneg y, mul_nonneg (sq_nonneg (L : ℝ)) hr]

variable [TopologicalSpace A] [Zero A] {φ : A → X → (Fin n → ℂ) → (Fin n → ℂ)} {r : A → ℝ}

/-- The input can have different values on different charts. The estimate
is uniform over all pieces and includes space-time pairs on the initial face. -/
theorem exists_chartPieces_move (u : ↥(chartPieces s K α)) (hβ : 0 < β)
    (ha : β < α) (L : ℝ≥0) (hr : Tendsto r (𝓝 0) (𝓝 0))
    (h0 : ∀ i ∈ s, ∀ z ∈ D i, φ 0 i z = z)
    (hφ : ∀ᶠ a in 𝓝 0, ∀ i ∈ s, MapsTo (φ a i) (D i) (K i) ∧
      LipschitzOnWith L (φ a i) (D i) ∧ ∀ z ∈ D i, dist (φ a i z) z ≤ r a) :
    ∃ b : A → ↥(chartPieces s D β), ContinuousAt b 0 ∧
      ∀ᶠ a in 𝓝 0, ∀ p : P, ∃ h : φ a p.1 p.2.val.2 ∈ K p.1,
        (b a).val.1 p =
          u.val.1 ⟨p.1,⟨(p.2.val.1,φ a p.1 p.2.val.2),p.2.property.1,h⟩⟩ := by
  obtain ⟨S,hS,hs⟩ := hφ.exists_mem
  have hmap (a : A) (ha : a ∈ S) (p : P) : φ a p.1 p.2.val.2 ∈ K p.1 :=
    (hs a ha p.1 p.1.property).1 p.2.property.2
  have hw (a : A) (ha : a ∈ S) :
      ∃ f : P → ℝ, ∀ p, f p =
        u.val.1 ⟨p.1,⟨(p.2.val.1,φ a p.1 p.2.val.2),p.2.property.1,hmap a ha p⟩⟩ :=
    ⟨fun p ↦ u.val.1 ⟨p.1,⟨(p.2.val.1,φ a p.1 p.2.val.2),p.2.property.1,hmap a ha p⟩⟩,
      fun _ ↦ rfl⟩
  choose! f hf using hw
  let c := (1 + (L : ℝ) ^ 2) ^ (α / 2)
  let C := ‖u‖ * c
  let Q := (Σ i : ↥s, ↥(J ×ˢ D i) × ↥(J ×ˢ D i))
  let d := fun q : Q ↦ dist q.2.1.val.2 q.2.2.val.2 ^ 2 +
    |q.2.1.val.1 - q.2.2.val.1|
  let a₁ := fun q : Q ↦ (⟨q.1,q.2.1⟩ : P)
  let a₂ := fun q : Q ↦ (⟨q.1,q.2.2⟩ : P)
  have hc : 1 ≤ c := Real.one_le_rpow (by simp) (by linarith)
  have hu : ‖u‖ ≤ C := le_mul_of_one_le_right (norm_nonneg _) hc
  have hC := (norm_nonneg _).trans hu
  have hd (q : Q) : 0 ≤ d q := add_nonneg (sq_nonneg _) (abs_nonneg _)
  have hlim : Tendsto (fun a ↦ r a ^ 2) (𝓝 0) (𝓝 0) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hr.pow 2
  have hh : ∀ᶠ a in 𝓝 0, (∀ p, ‖f a p‖ ≤ C) ∧
      (∀ q, ‖f a (a₁ q) - f a (a₂ q)‖ ≤ C * d q ^ (α / 2)) ∧
      0 ≤ r a ^ 2 ∧ ∀ p, ‖f a p - f 0 p‖ ≤ C * (r a ^ 2) ^ (α / 2) := by
    filter_upwards [hS] with a h
    refine ⟨?_,?_,sq_nonneg _,?_⟩
    · intro p
      rw [hf a h]
      exact ((holderGraph.norm_le_iff u (norm_nonneg _)).mp le_rfl).1 _ |>.trans hu
    · rintro ⟨i,p,q⟩
      rw [hf a h, hf a h]
      refine (chart_bound u i _ _).trans ?_
      have hl := (hs a h i i.property).2.1.dist_le_mul _ p.property.2 _ q.property.2
      have hd' := distance_scale dist_nonneg
        (abs_nonneg (p.val.1 - q.val.1)) hl
      dsimp only [C,c]
      rw [mul_assoc, ← Real.mul_rpow (by positivity) (hd _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hd' (by linarith)) (norm_nonneg _)
    · rintro ⟨i,p⟩
      rw [hf a h,hf 0 (mem_of_mem_nhds hS)]
      refine (chart_bound u i _ _).trans ?_
      dsimp only
      rw [h0 i i.property p.val.2 p.property.2,sub_self,abs_zero,add_zero]
      have hz := (hs a h i i.property).2.2 _ p.property.2
      exact mul_le_mul hu
        (Real.rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ dist_nonneg hz 2)
          (by linarith)) (by positivity) hC
  obtain ⟨b,hb,hb'⟩ := holderGraph.exists_continuousAt_rpow
    (a := a₁) (b := a₂) hd (show 0 < β / 2 by positivity)
    (show β / 2 < α / 2 by linarith) hC hlim f hh
  refine ⟨b,hb,?_⟩
  filter_upwards [hS,hb'] with a h he
  exact fun p ↦ ⟨hmap a h p,(he p).trans (hf a h p)⟩

end KAWA
