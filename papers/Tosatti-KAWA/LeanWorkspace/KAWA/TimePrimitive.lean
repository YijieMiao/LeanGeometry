module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import LeanWorkspace.KAWA.ParameterIntegral
public import LeanWorkspace.KAWA.SmoothFamily
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-!
# The time primitive in KAWA §3.2

All time regularity is local to the half-open interval [0,T). In particular
the value of the integrand before zero is immaterial, including for the
derivative at zero.
-/

public section

namespace KAWA

open Set Filter MeasureTheory
open scoped Topology ContDiff

section Continuous

variable {X : Type*} [TopologicalSpace X] {T : ℝ} {f : X × ℝ → ℝ}

/-- Clamp time to a compact subinterval containing the whole integration
path. This is a continuous extension used only for the local argument. -/
private theorem continuous_truncation (hf : ContinuousOn f (univ ×ˢ Ico 0 T))
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∃ b : ℝ, t < b ∧ ∃ g : X → ℝ → ℝ, Continuous g.uncurry ∧
      (∀ x, g x t = f (x, t)) ∧
      ∀ x r, r ∈ Icc 0 b → (∫ s in (0 : ℝ)..r, f (x, s)) = ∫ s in (0 : ℝ)..r, g x s := by
  obtain ⟨b, hb, hbT⟩ := exists_between ht.2
  have hb₀ := ht.1.trans hb.le
  let g := fun (x : X) (r : ℝ) ↦ f (x, min (max 0 r) b)
  have he (x : X) (r : ℝ) (hr : r ∈ Icc 0 b) : g x r = f (x, r) := by
    simp only [g, max_eq_right hr.1, min_eq_left hr.2]
  refine ⟨b, hb, g, ?_, fun x ↦ he x t ⟨ht.1, hb.le⟩, ?_⟩
  · exact hf.comp_continuous
      (continuous_fst.prodMk ((continuous_const.max continuous_snd).min continuous_const))
      (fun _ ↦ ⟨mem_univ _, le_min (le_max_left _ _) hb₀, (min_le_right _ _).trans_lt hbT⟩)
  · intro x r hr
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr.1]
    exact fun s hs ↦ (he x s ⟨hs.1, hs.2.trans hr.2⟩).symm

/-- The primitive starting at zero is jointly continuous in space and time. -/
theorem continuousOn_timePrimitive (hf : ContinuousOn f (univ ×ˢ Ico 0 T)) :
    ContinuousOn (fun p : X × ℝ ↦ ∫ s in (0 : ℝ)..p.2, f (p.1, s)) (univ ×ˢ Ico 0 T) := by
  intro p hp
  obtain ⟨b, hb, g, hg, -, he⟩ := continuous_truncation hf hp.2
  have h := intervalIntegral.continuous_parametric_primitive_of_continuous
    (a₀ := 0) (μ := volume) hg
  refine h.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hp
  have hlt : ∀ᶠ q in 𝓝 p, q.2 < b :=
    (continuous_snd.tendsto p).eventually (Iio_mem_nhds hb)
  filter_upwards [self_mem_nhdsWithin, hlt.filter_mono nhdsWithin_le_nhds] with q hq hq'
  exact he q.1 q.2 ⟨hq.2.1, hq'.le⟩

/-- Fundamental theorem of calculus for the half-open time interval,
including the one-sided derivative at the initial time. -/
theorem hasDerivWithinAt_timePrimitive (hf : ContinuousOn f (univ ×ˢ Ico 0 T))
    (t : ℝ) (ht : t ∈ Ico 0 T) (x : X) :
    HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, f (x, s)) (f (x, t)) (Ico 0 T) t := by
  obtain ⟨b, hb, g, hg, ht', he⟩ := continuous_truncation hf ht
  have hc : Continuous (g x) := hg.comp ((continuous_const (y := x)).prodMk continuous_id)
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [ht' x] at h
  refine h.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with r hr hr'
  exact he x r ⟨hr.1, le_of_lt hr'⟩

end Continuous

section Model

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E}

omit [NormedSpace ℝ E] in
/-- Segments from a fixed time to a nearby time remain in any prescribed
neighbourhood of the base space-time point, after shrinking the neighbourhood. -/
private theorem eventually_vertical_segments {t : ℝ} {z : E} {W : Set (ℝ × E)}
    (hW : W ∈ 𝓝 (t, z)) : ∀ᶠ p in 𝓝 (t, z), ∀ r ∈ uIcc t p.1, (r, p.2) ∈ W := by
  obtain ⟨u, hu, v, hv, hsub⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨a, b, ht, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) hv] with p hp r hr
  exact hsub ⟨hab (ordConnected_Ioo.uIcc_subset ht hp.1 hr), hp.2⟩

/-- Affine parametrization of a segment, including a segment of length zero. -/
private theorem affine_time_mem {s : ℝ} (hs : s ∈ uIcc (0 : ℝ) 1) (t r : ℝ) :
    (r - t) * s + t ∈ uIcc t r := by
  rw [uIcc_of_le zero_le_one] at hs
  rcases le_total t r with h | h
  · exact mem_uIcc_of_le (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr h) hs.1))
      (by linarith [mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr h)])
  · exact mem_uIcc_of_ge (by linarith [mul_le_mul_of_nonpos_left hs.2 (sub_nonpos.mpr h)])
      (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hs.1))

/-- A local primitive based at the time coordinate of the point is smooth
at that point. For each finite order, use the corresponding neighbourhood
of differentiability and change variables to a fixed integration interval. -/
theorem contDiffAt_short_primitive {G : ℝ × E → F} {t : ℝ} {z : E}
    (hG : ContDiffAt ℝ ∞ G (t, z)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ ∫ r in t..p.1, G (r, p.2)) (t, z) := by
  let H := fun (p : ℝ × E) (s : ℝ) ↦ G ((p.1 - t) * s + t, p.2)
  have he : (fun p : ℝ × E ↦ ∫ r in t..p.1, G (r, p.2)) =
      (fun p : ℝ × E ↦ p.1 - t) • (fun p ↦ ∫ s in (0 : ℝ)..1, H p s) := by
    funext p
    change (∫ r in t..p.1, G (r, p.2)) = (p.1 - t) • (∫ s in (0 : ℝ)..1, H p s)
    simpa only [H, mul_zero, zero_add, mul_one, sub_add_cancel] using
      (intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
        (fun r ↦ G (r, p.2)) (p.1 - t) t).symm
  rw [he]
  apply (contDiff_fst.contDiffAt.sub contDiffAt_const).smul
  refine contDiffAt_infty.mpr fun k ↦ ?_
  obtain ⟨W, hW, hw⟩ := hG.contDiffOn (m := (↑k : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨D, hD, ho, hp⟩ := mem_nhds_iff.mp (eventually_vertical_segments hW)
  have hh : ContDiffOn ℝ (↑(k : ℕ∞)) H.uncurry (D ×ˢ uIcc 0 1) := by
    let P : (ℝ × E) × ℝ → ℝ × E := fun q ↦ ((q.1.1 - t) * q.2 + t, q.1.2)
    have hP : ContDiff ℝ (↑(k : ℕ∞)) P := by
      dsimp [P]
      fun_prop
    exact hw.comp hP.contDiffOn fun q hq ↦ hD hq.1 _ (affine_time_mem hq.2 t q.1.1)
  exact (hh.parametric_intervalIntegral (μ := volume) ho).contDiffAt (ho.mem_nhds hp)

/-- Spatial smoothness of a time slice follows from the local extension
property even if the time lies on the boundary. -/
theorem LocallySmoothOnProduct.contDiffOn_slice {s : Set ℝ} {f : ℝ → E → F}
    (h : LocallySmoothOnProduct s U f) (hU : IsOpen U) {t : ℝ} (ht : t ∈ s) :
    ContDiffOn ℝ ∞ (f t) U := by
  refine hU.contDiffOn_iff.mpr fun z hz ↦ ?_
  obtain ⟨G, hG, he⟩ := h t z ht hz
  have hi : Tendsto (fun y ↦ (t, y)) (𝓝 z) (𝓝[s ×ˢ U] (t, z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_const.prodMk continuous_id).continuousAt
    · exact (hU.eventually_mem hz).mono fun _ hy ↦ ⟨ht, hy⟩
  exact (hG.comp z (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq
    (hi.eventually he)

/-- Preserve joint regularity of a Banach-valued family on a half-open
time interval. The primitive up to the fixed time is spatially smooth.
Only the short final segment uses the local extension at the given point. -/
theorem LocallySmoothOnProduct.timePrimitive [CompleteSpace F] {T : ℝ} {f : ℝ → E → F}
    (h : LocallySmoothOnProduct (Ico 0 T) U f) (hU : IsOpen U) :
    LocallySmoothOnProduct (Ico 0 T) U (fun t x ↦ ∫ s in (0 : ℝ)..t, f s x) := by
  intro t z ht hz
  have h₀ : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, ht.1.trans_lt ht.2⟩
  have hsub := ordConnected_Ico.uIcc_subset h₀ ht
  have hi : ContDiffAt ℝ ∞ (fun x ↦ ∫ s in (0 : ℝ)..t, f s x) z :=
    (contDiffOn_parameterIntegral f hU (fun _ hs ↦ h.contDiffOn_slice hU (hsub hs))
      (fun k ↦ (h.continuousOn_iteratedFDeriv hU k).mono (prod_mono_left hsub))).contDiffAt
        (hU.mem_nhds hz)
  obtain ⟨G, hG, he⟩ := h t z ht hz
  refine ⟨fun p ↦ (∫ s in (0 : ℝ)..t, f s p.2) + ∫ s in t..p.1, G (s, p.2),
    (ContDiffAt.comp (g := fun y ↦ ∫ s in (0 : ℝ)..t, f s y) (f := Prod.snd) (t,z)
      hi contDiff_snd.contDiffAt).add (contDiffAt_short_primitive hG), ?_⟩
  obtain ⟨W, hW, hEq⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  filter_upwards [self_mem_nhdsWithin, (eventually_vertical_segments hW).filter_mono
    nhdsWithin_le_nhds] with p hp hseg
  have hsub' := ordConnected_Ico.uIcc_subset ht hp.1
  have hc : ContinuousOn (fun s ↦ f s p.2) (Ico 0 T) :=
    h.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hs ↦ ⟨hs, hp.2⟩
  have heq : (∫ s in t..p.1, f s p.2) = ∫ s in t..p.1, G (s, p.2) :=
    intervalIntegral.integral_congr fun s hs ↦ hEq ⟨hseg s hs, hsub' hs, hp.2⟩
  rw [← heq]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hc.mono hsub).intervalIntegrable (hc.mono hsub').intervalIntegrable).symm

end Model

section Manifold

open scoped Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {f : X × ℝ → ℝ} {T : ℝ}

/-- Smooth real scalar family on the half-open cylinder, in the same
local extension convention as metric families. -/
@[expose] def SmoothScalarFamily (f : X × ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ e : Chart n X, LocallySmoothOnProduct (Ico 0 T) e.val.target
    (fun t z ↦ f (e.val.symm z, t))

theorem SmoothScalarFamily.timePrimitive (hf : SmoothScalarFamily (n := n) f T) :
    SmoothScalarFamily (n := n) (fun p ↦ ∫ s in (0 : ℝ)..p.2, f (p.1,s)) T :=
  fun e ↦ (hf e).timePrimitive e.val.open_target

end Manifold

end KAWA
