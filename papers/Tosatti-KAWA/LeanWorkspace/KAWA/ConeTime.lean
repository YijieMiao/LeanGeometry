module

public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Rays in open convex cones

Topological vector space arguments from §§2.1, 3.1–3.2 and 4.1 of the KAWA
notes. These results do not assume the existence of any geometric flow.
-/

public section

namespace KAWA

open Set Filter
open scoped Topology Pointwise ENNReal

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The supremum in (3.1) for a ray with velocity `v`. -/
@[expose] noncomputable def coneTime (C : ConvexCone ℝ E) (w v : E) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {t : ℝ | 0 < t ∧ w + t • v ∈ C})

/-- Write the normalized ray in the notation of the supremum in (3.1). -/
theorem coneTime_neg_two_pi_eq (C : ConvexCone ℝ E) (w c : E) :
    coneTime C w ((2 * Real.pi) • (-c)) =
      sSup (ENNReal.ofReal '' {t : ℝ | 0 < t ∧ w - (2 * Real.pi * t) • c ∈ C}) := by
  simp only [coneTime, smul_smul, mul_comm _ (2 * Real.pi), smul_neg, sub_eq_add_neg]

variable [TopologicalSpace E] [IsTopologicalAddGroup E]
  {C : ConvexCone ℝ E} {w v : E}

/-- The cone theoretic addition rule in Corollary 2.3. -/
theorem add_mem_of_mem_cone_closure (hC : IsOpen (C : Set E))
    (hv : v ∈ closure (C : Set E)) (hw : w ∈ C) : v + w ∈ C := by
  have h : w + v ∈ (C : Set E) + closure (C : Set E) := Set.add_mem_add hw hv
  rw [hC.add_closure, add_comm w v] at h
  obtain ⟨x, hx, y, hy, heq⟩ := Set.mem_add.mp h
  rw [← heq]
  exact C.add_mem hx hy

variable [ContinuousSMul ℝ E]

/-- Closure criterion underlying (2.1), before lifting classes to forms. -/
theorem mem_cone_closure_iff (hC : IsOpen (C : Set E)) (hw : w ∈ C) :
    v ∈ closure (C : Set E) ↔ ∀ ε : ℝ, 0 < ε → v + ε • w ∈ C := by
  refine ⟨fun hv _ hε ↦ add_mem_of_mem_cone_closure hC hv (C.smul_mem hε hw), ?_⟩
  intro h
  have hc : Continuous fun t : ℝ ↦ v + t • w :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto (fun t : ℝ ↦ v + t • w) (𝓝[>] 0) (𝓝 v) :=
    tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto' 0 v (by rw [zero_smul, add_zero]))
  exact mem_closure_of_tendsto ht
    (Eventually.mono self_mem_nhdsWithin fun t ht ↦ h t ht)

/-- Convex interpolation between an interior point and a closure point
stays inside until the final instant. -/
theorem ray_mem_before_closure (hC : IsOpen (C : Set E)) (hw : w ∈ C)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t < T) (hT : w + T • v ∈ closure (C : Set E)) :
    w + t • v ∈ C := by
  have hpos := ht.trans_lt htT
  have ha : 0 < 1 - t / T := sub_pos.mpr ((div_lt_one hpos).mpr htT)
  have hw' : w ∈ interior (C : Set E) := by rwa [hC.interior_eq]
  have h := C.convex.combo_interior_closure_mem_interior hw' hT ha
    (div_nonneg ht hpos.le) (sub_add_cancel 1 (t / T))
  rw [hC.interior_eq, smul_add, smul_smul, div_mul_cancel₀ _ hpos.ne',
    ← add_assoc, ← add_smul, sub_add_cancel, one_smul] at h
  exact h

/-- The cone times on the nonnegative ray form a half-open interval. -/
theorem ray_mem_iff_lt_coneTime (hC : IsOpen (C : Set E)) (hw : w ∈ C)
    {t : ℝ} (ht : 0 ≤ t) :
    w + t • v ∈ C ↔ ENNReal.ofReal t < coneTime C w v := by
  rw [coneTime, lt_sSup_iff]
  constructor
  · intro h
    have hc : Continuous fun s : ℝ ↦ w + s • v :=
      continuous_const.add (continuous_id.smul continuous_const)
    have he : ∀ᶠ s : ℝ in 𝓝[>] t, w + s • v ∈ C :=
      mem_nhdsWithin_of_mem_nhds ((hc.tendsto t) (hC.mem_nhds h))
    have hgt : ∀ᶠ s : ℝ in 𝓝[>] t, t < s := self_mem_nhdsWithin
    obtain ⟨s, hs, hts⟩ := (he.and hgt).exists
    have hpos := ht.trans_lt hts
    exact ⟨_, ⟨s, ⟨hpos, hs⟩, rfl⟩, (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hts⟩
  · rintro ⟨_, ⟨s, ⟨hs, hmem⟩, rfl⟩, hlt⟩
    exact ray_mem_before_closure hC hw ht ((ENNReal.ofReal_lt_ofReal_iff hs).mp hlt)
      (subset_closure hmem)

theorem coneTime_pos (hC : IsOpen (C : Set E)) (hw : w ∈ C) (v : E) :
    0 < coneTime C w v := by
  simpa only [ENNReal.ofReal_zero] using
    (ray_mem_iff_lt_coneTime (v := v) hC hw le_rfl).mp (by rw [zero_smul, add_zero]; exact hw)

/-- The ray continues indefinitely exactly in the closure directions. -/
theorem coneTime_eq_top_iff (hC : IsOpen (C : Set E)) (hw : w ∈ C) :
    coneTime C w v = ∞ ↔ v ∈ closure (C : Set E) := by
  constructor
  · intro h
    refine (mem_cone_closure_iff hC hw).mpr ?_
    intro ε hε
    have hr := (ray_mem_iff_lt_coneTime (v := v) hC hw (inv_pos.mpr hε).le).mpr
      (by rw [h]; exact ENNReal.ofReal_lt_top)
    have h' := C.smul_mem hε hr
    rwa [smul_add, smul_inv_smul₀ hε.ne', add_comm] at h'
  · intro hv
    by_contra h
    have ht := ENNReal.toReal_pos (coneTime_pos hC hw v).ne' h
    have hd := map_mem_closure (continuous_const_smul (coneTime C w v).toReal) hv
      (t := (C : Set E)) (fun _ hx ↦ C.smul_mem ht hx)
    have hr := add_mem_of_mem_cone_closure hC hd hw
    rw [add_comm, ray_mem_iff_lt_coneTime hC hw ht.le, ENNReal.ofReal_toReal h] at hr
    exact lt_irrefl _ hr

/-- A finite endpoint lies in the frontier, as used in §4.1. -/
theorem ray_mem_frontier_of_coneTime_ne_top (hC : IsOpen (C : Set E)) (hw : w ∈ C)
    (hfin : coneTime C w v ≠ ∞) :
    w + (coneTime C w v).toReal • v ∈ frontier (C : Set E) := by
  have ht := ENNReal.toReal_pos (coneTime_pos hC hw v).ne' hfin
  rw [hC.frontier_eq]
  constructor
  · have hc : Continuous fun s : ℝ ↦ w + s • v :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem : (coneTime C w v).toReal ∈ closure (Ico 0 (coneTime C w v).toReal) := by
      rw [closure_Ico ht.ne]
      exact ⟨ht.le, le_rfl⟩
    refine map_mem_closure (f := fun s : ℝ ↦ w + s • v) hc hmem ?_
    intro t h
    exact (ray_mem_iff_lt_coneTime hC hw h.1).mpr
      ((ENNReal.ofReal_lt_iff_lt_toReal h.1 hfin).mpr h.2)
  · intro h
    have hlt := (ray_mem_iff_lt_coneTime hC hw ht.le).mp h
    rw [ENNReal.ofReal_toReal hfin] at hlt
    exact lt_irrefl _ hlt

/-- Conversely, every positive time at which the ray hits the frontier is
its maximal cone time. -/
theorem coneTime_eq_of_ray_mem_frontier (hC : IsOpen (C : Set E)) (hw : w ∈ C)
    {T : ℝ} (hT : 0 < T) (hfront : w + T • v ∈ frontier (C : Set E)) :
    coneTime C w v = ENNReal.ofReal T := by
  rw [hC.frontier_eq] at hfront
  refine le_antisymm (not_lt.mp fun h ↦ hfront.2
    ((ray_mem_iff_lt_coneTime hC hw hT.le).mpr h)) ?_
  refine le_of_forall_lt_imp_le_of_dense ?_
  intro r hr
  have hlt := ENNReal.toReal_lt_of_lt_ofReal hr
  have hmem := ray_mem_before_closure hC hw ENNReal.toReal_nonneg hlt hfront.1
  have htime := (ray_mem_iff_lt_coneTime hC hw ENNReal.toReal_nonneg).mp hmem
  rw [ENNReal.ofReal_toReal (hr.trans ENNReal.ofReal_lt_top).ne] at htime
  exact htime.le

/-- Unboundedness of the real time set, without passing to a limit in `E`. -/
theorem not_bddAbove_ray_iff (hC : IsOpen (C : Set E)) (hw : w ∈ C) :
    ¬ BddAbove {t : ℝ | 0 < t ∧ w + t • v ∈ C} ↔ v ∈ closure (C : Set E) := by
  rw [not_bddAbove_iff, ← coneTime_eq_top_iff hC hw]
  constructor
  · intro h
    by_contra hfin
    obtain ⟨s, ⟨hs, hmem⟩, hlt⟩ := h (coneTime C w v).toReal
    have htime := (ray_mem_iff_lt_coneTime hC hw hs.le).mp hmem
    exact hlt.not_ge ((ENNReal.ofReal_lt_iff_lt_toReal hs.le hfin).mp htime).le
  · intro h x
    obtain ⟨s, hs⟩ := exists_gt (max 0 x)
    have hpos := (le_max_left _ _).trans_lt hs
    refine ⟨s, ⟨hpos, ?_⟩, (le_max_right _ _).trans_lt hs⟩
    exact (ray_mem_iff_lt_coneTime hC hw hpos.le).mpr (h ▸ ENNReal.ofReal_lt_top)

/-- The normalization of Corollary 3.2, with `c` representing the first Chern class. -/
theorem coneTime_neg_two_pi_eq_top_iff (hC : IsOpen (C : Set E)) (hw : w ∈ C) (c : E) :
    coneTime C w ((2 * Real.pi) • (-c)) = ∞ ↔ -c ∈ closure (C : Set E) := by
  have hp : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  rw [coneTime_eq_top_iff hC hw]
  constructor
  · intro h
    have h' := map_mem_closure (continuous_const_smul (2 * Real.pi)⁻¹) h
      (t := (C : Set E)) (fun _ hx ↦ C.smul_mem (inv_pos.mpr hp) hx)
    rwa [inv_smul_smul₀ hp.ne'] at h'
  · intro h
    exact map_mem_closure (continuous_const_smul (2 * Real.pi)) h (fun _ hx ↦ C.smul_mem hp hx)

/-- The finite time in the converse construction of Proposition 4.1. -/
theorem coneTime_of_shift_mem (hC : IsOpen (C : Set E)) {α c : E}
    (hα : α ∈ frontier (C : Set E)) {a : ℝ} (ha : 0 < a) (hshift : α + a • c ∈ C) :
    coneTime C (α + a • c) ((2 * Real.pi) • (-c)) = ENNReal.ofReal (a / (2 * Real.pi)) := by
  have hp : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  apply coneTime_eq_of_ray_mem_frontier hC hshift (div_pos ha hp)
  rwa [smul_smul, div_mul_cancel₀ _ hp.ne', smul_neg, add_neg_cancel_right]

/-- At the class level a boundary point is realized at finite time exactly
when it can be shifted into the cone in the `c` direction. -/
theorem exists_coneTime_endpoint_iff (hC : IsOpen (C : Set E)) {α c : E}
    (hα : α ∈ frontier (C : Set E)) :
    (∃ w ∈ C, ∃ T : ℝ, 0 < T ∧
      coneTime C w ((2 * Real.pi) • (-c)) = ENNReal.ofReal T ∧
      w - (2 * Real.pi * T) • c = α) ↔ ∃ a : ℝ, 0 < a ∧ α + a • c ∈ C := by
  have hp : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  constructor
  · rintro ⟨w, hw, T, hT, _, rfl⟩
    exact ⟨_, mul_pos hp hT, by rwa [sub_add_cancel]⟩
  · rintro ⟨a, ha, hmem⟩
    refine ⟨_, hmem, _, div_pos ha hp, coneTime_of_shift_mem hC hα ha hmem, ?_⟩
    rw [mul_div_cancel₀ _ hp.ne', add_sub_cancel_right]

end KAWA
