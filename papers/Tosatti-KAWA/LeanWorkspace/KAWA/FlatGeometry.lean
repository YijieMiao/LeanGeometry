module

public import LeanWorkspace.KAWA.FlatTorus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local metric and minimizing segments for the flat torus model

The Euclidean quotient is locally isometric to the plane and has minimizing
segments. In coordinates of the original square, the local squared distance
is exactly the specified quadratic form. No assumed distance estimate enters
these proofs.
-/

public section
noncomputable section

namespace KAWA.Flat
open Set Metric Filter Topology
open scoped NNReal

private theorem eq_zero_of_short (r : ℝ) (hr : |r| < 1/2) (h : (r : Circle) = 0) : r = 0 := by
  have e := (AddCircle.norm_coe_eq_abs_iff 1 (x := r) one_ne_zero).mpr (by
    rw [abs_one]
    exact hr.le)
  rw [h, norm_zero] at e
  exact abs_eq_zero.mp e.symm

/-- The lattice of periods is discrete, including for very small positive parameters. -/
theorem short_period (a : Ioi (0 : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z‖ < δ → (z : Torus a) = 0 → z = 0 := by
  let u := fun z : ℂ => z.re - a.val * (z.im / a.val ^ 2)
  let v := fun z : ℂ => z.im / a.val ^ 2
  have hu : Continuous fun z => |u z| := by unfold u; fun_prop
  have hv : Continuous fun z => |v z| := by unfold v; fun_prop
  have h : ∀ᶠ z in 𝓝 (0 : ℂ), |u z| < 1 / 2 ∧ |v z| < 1 / 2 :=
    (hu.continuousAt.eventually (gt_mem_nhds (by simp [u]))).and
      (hv.continuousAt.eventually (gt_mem_nhds (by simp [v])))
  obtain ⟨δ, hd, hb⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ, hd, ?_⟩
  intro z hz he
  have hh := hb (show z ∈ ball (0 : ℂ) δ by simpa using hz)
  have he' : ((↑(u z) : Circle), (↑(v z) : Circle)) = 0 :=
    (QuotientAddGroup.eq_zero_iff z).mp he
  have hx := eq_zero_of_short _ hh.1 (congrArg Prod.fst he')
  have hy := eq_zero_of_short _ hh.2 (congrArg Prod.snd he')
  have hy' : z.im = 0 := (div_eq_zero_iff.mp hy).resolve_right (pow_ne_zero 2 (ne_of_gt a.property))
  exact Complex.ext (by simpa [u, hy'] using hx) hy'

/-- The quotient map preserves the distance between all sufficiently close pairs. -/
theorem local_isometry (a : Ioi (0 : ℝ)) :
    ∃ r : ℝ, 0 < r ∧ ∀ z w : ℂ, dist z w < r →
      dist (z : Torus a) (w : Torus a) = dist z w := by
  obtain ⟨δ, hδ, hp⟩ := short_period a
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro z w h
  rw [dist_eq_norm] at h
  rw [dist_eq_norm, dist_eq_norm, ← QuotientAddGroup.mk_sub]
  refine le_antisymm QuotientAddGroup.norm_mk_le_norm (QuotientAddGroup.le_norm_iff.mpr ?_)
  intro b hb
  by_contra! h'
  have e := hp (b - (z-w)) ((norm_sub_le _ _).trans_lt (by linarith))
    (by rw [QuotientAddGroup.mk_sub, hb, sub_self])
  exact h'.ne (congrArg norm (sub_eq_zero.mp e))

/-- Local coordinates in which the torus is marked by a fixed pair of circles. -/
theorem local_squared_distance (a : Ioi (0 : ℝ)) :
    ∀ᶠ v : ℝ × ℝ in 𝓝 0, ∀ p : Torus a,
      dist (p + (marking a).symm (↑v.1, ↑v.2)) p ^ 2 = torusForm a.val v := by
  obtain ⟨r,hr,h⟩ := local_isometry a
  have h₀ : shear a.val 0 = 0 := by apply Complex.ext <;> simp [shear]
  have hs : Tendsto (shear a.val) (𝓝 0) (𝓝 0) :=
    h₀ ▸ (continuous_shear a.val).continuousAt (x := 0)
  filter_upwards [hs (Metric.ball_mem_nhds _ hr)] with v hv
  intro p
  have he : (marking a).symm (↑v.1, ↑v.2) = (↑(shear a.val v) : Torus a) :=
    (marking a).symm_apply_eq.mpr (reduce_shear _ _).symm
  have he' := h (shear a.val v) 0 hv
  rw [QuotientAddGroup.mk_zero, dist_zero_right, dist_zero_right] at he'
  rw [he, dist_eq_norm, add_sub_cancel_left, he', norm_shear_sq]

/-- Minimal Euclidean lift of every displacement. -/
theorem minimizing_lift {a : Ioi (0 : ℝ)} (x : Torus a) :
    ∃ z : ℂ, (z : Torus a) = x ∧ ‖z‖ = ‖x‖ := by
  have hc : IsClosed {z : ℂ | (z : Torus a) = x} :=
    isClosed_singleton.preimage QuotientAddGroup.continuous_mk
  have hn : {z : ℂ | (z : Torus a) = x}.Nonempty :=
    QuotientAddGroup.mk'_surjective _ x
  obtain ⟨z,hz,h⟩ := hc.exists_infDist_eq_dist hn 0
  rw [dist_zero_left, ← QuotientAddGroup.norm_eq_infDist] at h
  exact ⟨z,hz,h.symm⟩

/-- Constant-speed minimizing segments for the actual quotient metric. -/
theorem minimizing_segment {a : Ioi (0 : ℝ)} (x y : Torus a) :
    ∃ γ : ℝ → Torus a, γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (γ s) (γ t) = |s-t| * dist x y := by
  obtain ⟨z,hz,hn⟩ := minimizing_lift (y-x)
  rw [← dist_eq_norm, dist_comm] at hn
  let γ : ℝ → Torus a := fun t => (↑(t • z) : Torus a) + x
  have h₀ : γ 0 = x := by simp [γ]
  have h₁ : γ 1 = y := by simp only [γ, one_smul, hz, sub_add_cancel]
  have hu (s t : ℝ) : dist (γ s) (γ t) ≤ |s-t| * dist x y := by
    dsimp only [γ]
    rw [dist_add_right, dist_eq_norm, ← QuotientAddGroup.mk_sub, ← sub_smul]
    exact QuotientAddGroup.norm_mk_le_norm.trans_eq (by rw [norm_smul, Real.norm_eq_abs, hn])
  have hl (s t : ℝ) (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t) :
      dist (γ s) (γ t) = |s-t| * dist x y := by
    refine le_antisymm (hu _ _) ?_
    have h := dist_triangle4 (γ 0) (γ s) (γ t) (γ 1)
    have ha := hu 0 s
    have hb := hu t 1
    rw [h₀, h₁] at h
    rw [h₀, zero_sub, abs_neg, abs_of_nonneg hs] at ha
    rw [h₁, abs_of_nonpos (sub_nonpos.mpr ht)] at hb
    rw [abs_of_nonpos (sub_nonpos.mpr hst)]
    linarith only [h, ha, hb]
  refine ⟨γ,h₀,h₁,?_⟩
  intro s hs t ht
  rcases le_total s t with h | h
  · exact hl s t hs.1 ht.2 h
  · rw [dist_comm, abs_sub_comm]
    exact hl t s ht.1 hs.2 h

end KAWA.Flat
