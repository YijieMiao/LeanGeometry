module

public import SmoothResidual
import all LeanGeometry.KahlerRicciFlow.PotentialDomain

/-! # Spatial slope and compact chart margins in the parabolic graph -/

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

omit [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] in
private theorem uniform_margin
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hK : ∀ i, IsCompact (K i)) {ε : ℝ} (hε : 0 < ε) (hl : a < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ^(1-a) ≤ ε ∧ ∀ i ∈ s, ∀ z ∈ K i,
      Metric.closedBall z δ ⊆ U i := by
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i ∈ s, ∀ z ∈ K i, Metric.closedBall z δ ⊆ U i := by
    refine (s.eventually_all).mpr fun i _ ↦ ?_
    obtain ⟨r,hr,h⟩ := (hK i).exists_cthickening_subset_open (ho i) (hk i)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)] with d hd z hz y hy
    exact h (Metric.mem_cthickening_of_dist_le y z r (K i) hz
      ((Metric.mem_closedBall.mp hy).trans hd.le))
  have h0 := sub_pos.mpr hl
  have ht := (Real.continuousAt_rpow_const 0 (1-a) (Or.inr h0.le)).continuousWithinAt
    (s := Ioi (0:ℝ))
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ^(1-a) < ε :=
    ht.eventually (gt_mem_nhds (by simpa [Real.zero_rpow h0.ne'] using hε))
  obtain ⟨δ,hδ,h₁,h₂⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and (hp.and h)).exists
  exact ⟨δ,hδ,h₁.le,h₂⟩

private theorem local_slope (v : ↥D) (i : ↥s) {y z : V} {δ : ℝ}
    (hδ : 0 ≤ δ) (hb : Metric.closedBall z δ ⊆ U i) (hd : dist y z ≤ δ) :
    ‖v.val.1 ((e i).val.symm y,τ) - v.val.1 ((e i).val.symm z,τ)‖ ≤ ‖v‖ * dist y z := by
  rw [dist_eq_norm]
  apply (convex_closedBall z δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x ↦ v.val.1 ((e i).val.symm x,τ))
    (f' := jetSlice v.val.2.2.1 i τ)
    (fun x hx ↦ (v.property.2.1 i τ x (hb hx)).1.hasFDerivWithinAt) _
    (Metric.mem_closedBall_self hδ) (Metric.mem_closedBall.mpr hd)
  intro x hx
  rw [KAWA.jetSlice_mem _ _ _ _ (hb hx)]
  exact (v.val.2.2.1.norm_coe_le_norm _).trans
    ((norm_fst_le v.val.2.2).trans ((norm_snd_le v.val.2).trans (norm_snd_le v.val)))

private theorem interpolate {A M d R L ε δ : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hd : 0 ≤ d) (hδ : 0 < δ) (hε : 0 < ε) (ha : 0 < a)
    (hε' : δ^(1-a) ≤ ε) (hl : a < 1) (he : d^a ≤ R)
    (h₁ : A ≤ M+M) (h₂ : d ≤ δ → A ≤ L*d) :
    A ≤ (ε*L + (1+2/δ^a)*M) * R := by
  have hp := Real.rpow_pos_of_pos hδ a
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  rcases le_or_gt d δ with ht|ht
  · refine (h₂ ht).trans ?_
    rcases hd.eq_or_lt with h|h
    · rw [← h,mul_zero]; positivity
    have hh := (Real.rpow_le_rpow hd ht (sub_pos.mpr hl).le).trans hε'
    calc
      _ = L * (d^(1-a) * d^a) := by rw [← Real.rpow_add h,sub_add_cancel,Real.rpow_one]
      _ ≤ _ := by
        rw [← mul_assoc,mul_comm L]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right hh hL).trans (le_add_of_nonneg_right (by positivity)))
          (Real.rpow_nonneg hd _)
  refine h₁.trans ?_
  calc
    _ = 2 / δ^a * M * δ^a := by field_simp; ring
    _ ≤ _ := by
      apply mul_le_mul _ (Real.rpow_le_rpow hδ.le ht.le ha.le) hp.le (by positivity)
      exact (mul_le_mul_of_nonneg_right
        (show 2/δ^a ≤ 1+2/δ^a from le_add_of_nonneg_left zero_le_one) hM).trans
        (le_add_of_nonneg_left (by positivity))

/-- An arbitrarily small coefficient on the graph norm pays for the
spatial differences. The second coefficient multiplies only a sup norm. -/
theorem slice_modulus (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hK : ∀ i, IsCompact (K i)) (ha : 0 < a) (hl : a < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ v : ↥D, ∀ M : ℝ, 0 ≤ M → (∀ x, ‖v.val.1 (x,τ)‖ ≤ M) →
      ∀ i : ↥s, ∀ y ∈ K i, ∀ z ∈ K i, ∀ d : ℝ, dist y z ^ 2 ≤ d →
      ‖v.val.1 ((e i).val.symm y,τ) - v.val.1 ((e i).val.symm z,τ)‖ ≤
        (ε*‖v‖ + B*M) * d^(a/2) := by
  obtain ⟨δ,hδ,hε',hb⟩ := uniform_margin (s := s) ho hk hK hε hl
  have hp := Real.rpow_pos_of_pos hδ a
  let B := 1+2/δ^a
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨B,hB,fun v M hm hv i y _ z hz d hd ↦ ?_⟩
  have he : dist y z ^ a ≤ d^(a/2) := by
    have h := Real.rpow_le_rpow (sq_nonneg _) hd (half_pos ha).le
    rwa [← Real.rpow_natCast_mul (dist_nonneg (x := y) (y := z)), Nat.cast_ofNat,
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  exact interpolate (norm_nonneg _) hm dist_nonneg hδ hε ha hε' hl he
    ((norm_sub_le _ _).trans (add_le_add (hv _) (hv _)))
    (local_slope v i hδ.le (hb i i.property z hz))

end KAWA.Elliptic
