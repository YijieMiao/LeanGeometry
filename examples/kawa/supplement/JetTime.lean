module

public import ClockExtension
public import DefectTransfer
import all CutoffError

/-!
# The global time derivative of a spatially localized potential

A time change preserves the initial half of the local solution. Multiplication
by a spatial cutoff and transport of a compactly supported field yield a
global source with a uniform bound. The time derivative is taken along the
whole unit interval, including both endpoints.
-/

public section
noncomputable section
namespace KAWA.Cutoff
open Set LeanGeometry
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal Topology Manifold ContDiff Classical

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1800000

variable {n : ℕ} {ι : Type*} [Fintype ι]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {K : X → Set (Fin n → ℂ)} {e : X → Chart n X} {α : ℝ≥0}

local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)

private theorem scalar_time {z : EU} {b τ : ℝ≥0} {χ : EU → ℝ}
    (hs : tsupport χ ⊆ Metric.closedBall z (b : ℝ))
    {u : ℝ → EU → ℝ} (hu : IsParabolicC2On (cylinder z b τ) u)
    {σ d : ℝ → ℝ} (hm : MapsTo σ J (Icc 0 (τ : ℝ)))
    (hd : ∀ t, HasDerivAt σ (d t) t)
    (x : EU) (t : ↥J) :
    HasDerivWithinAt (fun s ↦ χ x * u (σ s) x)
      (χ x * (d t.val * deriv (fun s ↦ u s x) (σ t.val))) J t.val := by
  by_cases hx : x ∈ tsupport χ
  · have h : DifferentiableAt ℝ (fun s ↦ u s x) (σ t.val) :=
      hu.2 (parabolicPoint (σ t.val) x) ⟨hm t.property, hs hx⟩
    exact ((h.hasDerivAt.hasDerivWithinAt.scomp t.val
      (hd t.val).hasDerivWithinAt hm).const_mul (χ x))
  · have hz : χ x = 0 := by_contra fun h ↦ hx (subset_tsupport χ h)
    simp only [hz,zero_mul]
    exact hasDerivWithinAt_const _ _ _

private theorem control_eq {A : Set (ParabolicPoint EU)} {C : ℝ≥0}
    {f g : ParabolicPoint EU → ℝ}
    (h : Controlled α C A f) (he : EqOn g f A) : Controlled α C A g := by
  have hfg : A.domRestrict g = A.domRestrict f := funext fun p ↦ he p.property
  exact ⟨fun p hp ↦ (congrArg norm (he hp)).trans_le (h.1 p hp), hfg.symm ▸ h.2⟩

variable [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- Realize the time derivative of the localized potential in the global
forcing graph. The derivative bound and time change precede the datum. -/
theorem exists_cutoff_time_forcing (L : EU ≃L[ℝ] V) (s : Finset X)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target) (ha : 0 < α) (hl : α < 1)
    (a : Chart n X) (z : EU) (r b τ : ℝ≥0) (_hr : 0 < r) (hrb : r < b) (_hb : b ≤ 1)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hm : MapsTo L (Metric.closedBall z (b : ℝ)) a.val.target)
    (χ : EU → ℝ) (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Metric.ball z (r : ℝ))
    (H B : ℝ≥0) :
    ∃ σ : ℝ → ℝ, MapsTo σ J (Icc 0 (τ : ℝ)) ∧
      EqOn σ id (Icc 0 (↑(τ/2 : ℝ≥0) : ℝ)) ∧ LipschitzWith 1 σ ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ F : ℝ≥0, ∀ u : ℝ → EU → ℝ, u 0 = 0 →
        IsParabolicC2On (cylinder z b τ) u →
        eParabolicC2HolderGaugeOn α (cylinder z b τ) u ≤ ↑(H * F) →
        Controlled α (B * F) (cylinder z r τ) (lower u) →
        ∀ v : ℝ → X → ℝ,
          (∀ t ∈ Icc 0 (τ : ℝ), ∀ y ∈ a.val.source,
            v t y = χ (L.symm (a.val y)) * u t (L.symm (a.val y))) →
          (∀ t ∈ Icc 0 (τ : ℝ), ∀ y ∉ a.val.source, v t y = 0) →
          ∃ g : ↥(chartForcing s e K (α : ℝ)), ‖g‖ ≤ C * F ∧ ∀ x, ∀ t : ↥J,
            HasDerivWithinAt (fun r ↦ v (σ r) x) (g.val.1 (x,t)) J t.val := by
  have hsub : Metric.closedBall z (r : ℝ) ⊆ Metric.closedBall z (b : ℝ) :=
    Metric.closedBall_subset_closedBall (show (r : ℝ) ≤ b from hrb.le)
  have hr := hs.trans Metric.ball_subset_closedBall
  have hh : MapsTo L (tsupport χ) a.val.target := fun _ hy ↦ hm (hsub (hr hy))
  let S := (a.val.symm ∘ L) '' tsupport χ
  have hS : IsCompact S :=
    ((isCompact_closedBall z (r : ℝ)).of_isClosed_subset (isClosed_tsupport χ) hr).image_of_continuousOn
      (a.val.continuousOn_symm.comp L.continuous.continuousOn hh)
  have hi (x) (hx : x ∈ S) :
      x ∈ a.val.source ∧ L.symm (a.val x) ∈ Metric.ball z (r : ℝ) := by
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨a.val.map_target (hh hy), ?_⟩
    rw [Function.comp_apply, a.val.right_inv (hh hy), L.symm_apply_apply]
    exact hs hy
  obtain ⟨σ, d, hσ, he, hL, hd, R, hR⟩ := exists_clock_extension z r hτ hτ1 hl.le
  obtain ⟨P,hP,hhP⟩ := exists_chartForcing_of_controlled_support L z r s hK ha hl.le a hS hi
  let m := fun y ↦ χ y • ContinuousLinearMap.id ℝ ℝ
  have hmc : ContDiff ℝ 1 m :=
    (hχ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).smul contDiff_const
  obtain ⟨M,hM⟩ := of_spatial (x := z) (R := r) (T := 1) hl.le hmc
  refine ⟨σ, hσ, he, hL, P * ((2 * M * (R * H) : ℝ≥0) : ℝ), by positivity, ?_⟩
  intro F u _ hu hg _ v hin hout
  let w := fun t x ↦ deriv (fun s ↦ u s x) t
  have htu : Controlled α (H * F) (cylinder z b τ) (parabolicTimeDerivative u) :=
    ⟨fun _ hp ↦ parabolicTimeDerivative_norm_le hg hp,
      parabolicTimeDerivative_holderWith_restrict hg⟩
  have hw : Controlled α (H * F) (cylinder z r τ) (fun p ↦ w p.time p.space) :=
    htu.mono (cylinder_mono hrb.le le_rfl) le_rfl
  have hdw := hM.apply (hR (H * F) w hw)
  let A := fun p : X × ℝ ↦ if p.1 ∈ a.val.source then
      let y := L.symm (a.val p.1)
      χ y * (d p.2 * w (σ p.2) y)
    else 0
  have hz (x : X) (hx : x ∉ S) (t : ℝ) : A (x,t) = 0 := by
    by_cases hi' : x ∈ a.val.source
    · have hz' : χ (L.symm (a.val x)) = 0 := by
        by_contra h
        apply hx
        refine ⟨_,subset_tsupport χ h,?_⟩
        rw [Function.comp_apply,L.apply_symm_apply,a.val.left_inv hi']
      simp only [A,ite_eq_left hi',hz',zero_mul]
    · simp only [A,ite_eq_right hi']
  have hA : Controlled α (2 * M * (R * (H * F))) (cylinder z r 1)
      (fun p ↦ A (a.val.symm (L p.space),p.time)) := by
    apply control_eq hdw
    intro p hp
    have h := hm (hsub hp.2)
    simp only [A,ite_eq_left (a.val.map_target h),a.val.right_inv h,L.symm_apply_apply]
    rfl
  obtain ⟨g,hg',heq⟩ := hhP 1 _ A (fun x hx t _ ↦ hz x hx t) hA
  refine ⟨g, ?_, ?_⟩
  · apply hg'.trans
    push_cast
    exact le_of_eq (by ring)
  · intro x t
    have ht : t.val ∈ Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) := by
      simpa only [NNReal.coe_one] using t.property
    rw [heq,projIcc_of_mem _ ht]
    by_cases hx : x ∈ a.val.source
    · have hv := scalar_time (hr.trans hsub) hu hσ hd (L.symm (a.val x)) t
      simp only [A,ite_eq_left hx]
      exact hv.congr (fun _ ht' ↦ hin _ (hσ ht') x hx) (hin _ (hσ t.property) x hx)
    · simp only [A,ite_eq_right hx]
      exact (hasDerivWithinAt_const _ _ (0 : ℝ)).congr
        (fun _ ht' ↦ hout _ (hσ ht') x hx) (hout _ (hσ t.property) x hx)

end KAWA.Cutoff
