module

public import LeanWorkspace.KAWA.ClosedForms
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # KAWA §5, agreement of the two smooth local limits on p. 38

The scale factors depend on time only. For each compact coordinate subset
one can therefore compare every spatial derivative using a scalar tending
to one. No time derivative, evolution equation or global extension of the
limiting metric is needed.
-/

public section
namespace KAWA
open Set Filter
open scoped ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {U : TopologicalSpace.Opens X} {w v : ℝ → ↥(closedForms n X)} {L : RawForm n X}

/-- Local smooth convergence on an open set, tested in every chart, at every
spatial derivative order (including zero), on each compact coordinate subset.
The values of the proposed limit outside the open set are unconstrained. -/
@[expose] def SmoothLimitOn (U : TopologicalSpace.Opens X) (w : ℝ → ↥(closedForms n X))
    (L : RawForm n X) : Prop :=
  ∀ e : Chart n X,
    (∀ z ∈ e.val.target ∩ e.val.symm ⁻¹' (U : Set X), ContDiffAt ℝ ∞ (L e) z) ∧
    ∀ (k : ℕ) (K : Set (Fin n → ℂ)), IsCompact K →
      K ⊆ e.val.target ∩ e.val.symm ⁻¹' (U : Set X) →
      TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ k ((w t).val e))
        (iteratedFDeriv ℝ k (L e)) atTop K

/-- Only the tail matters, in particular no choice at time zero affects the limit. -/
theorem SmoothLimitOn.congr (h : SmoothLimitOn U w L) (he : w =ᶠ[atTop] v) :
    SmoothLimitOn U v L := by
  intro e
  refine ⟨(h e).1, fun k K hK hsub ↦ ((h e).2 k K hK hsub).congr ?_⟩
  filter_upwards [he] with t ht
  rw [ht]
  exact fun _ _ ↦ rfl

private theorem uniform_smul_comp {A B : Type*} [TopologicalSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {K : Set A} (hK : IsCompact K) {f : A → B} (hf : ContinuousOn f K)
    {g : ℝ → A → B} (hg : TendstoUniformlyOn g f atTop K)
    {u c : ℝ → ℝ} (hu : Tendsto u atTop atTop) (hc : Tendsto c atTop (𝓝 1)) :
    TendstoUniformlyOn (fun t x ↦ c t • g (u t) x) f atTop K := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hf
  have hsmall : Tendsto (fun t ↦ ‖1 - c t‖ * M) atTop (𝓝 0) := by
    simpa using ((hc.const_sub 1).norm.mul_const M)
  have hbounded : ∀ᶠ t in atTop, ‖c t‖ < 2 :=
    hc.norm.eventually_lt_const (by simp)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  have hclose := hu.eventually (Metric.tendstoUniformlyOn_iff.mp hg (ε / 4) (by positivity))
  filter_upwards [hbounded, hsmall.eventually_lt_const (half_pos hε), hclose] with t ht h₁ h₂
  intro x hx
  calc
    dist (f x) (c t • g (u t) x) ≤
        dist (f x) (c t • f x) + dist (c t • f x) (c t • g (u t) x) := dist_triangle _ _ _
    _ = ‖1 - c t‖ * ‖f x‖ + ‖c t‖ * dist (f x) (g (u t) x) := by
      simp only [dist_eq_norm, ← norm_smul, sub_smul, one_smul, smul_sub]
    _ ≤ ‖1 - c t‖ * M + 2 * dist (f x) (g (u t) x) :=
      add_le_add (mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right ht.le dist_nonneg)
    _ < ε := by linarith only [h₁, h₂ x hx]

private theorem smooth_smul_comp (h : SmoothLimitOn U w L) {u c : ℝ → ℝ}
    (hu : Tendsto u atTop atTop) (hc : Tendsto c atTop (𝓝 1)) :
    SmoothLimitOn U (fun t ↦ c t • w (u t)) L := by
  intro e
  obtain ⟨hs,hlim⟩ := h e
  refine ⟨hs,?_⟩
  intro k K hK hsub
  have hcont : ContinuousOn (iteratedFDeriv ℝ k (L e)) K :=
    fun z hz ↦ ((hs z (hsub hz)).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  apply (uniform_smul_comp hK hcont (hlim k K hK hsub) hu hc).congr
  refine Eventually.of_forall fun t z hz ↦ ?_
  change c t • iteratedFDeriv ℝ k ((w (u t)).val e) z =
    iteratedFDeriv ℝ k (c t • (w (u t)).val e) z
  exact (iteratedFDeriv_const_smul_apply
    (((w (u t)).property.2.1 e z (hsub hz).1).1.of_le (by simp))).symm

/-- The rescaled initial flow and the normalized flow have exactly the
same local smooth limits. The identity of the scale factors is used only
at positive times. -/
theorem rescaled_limit_iff (U : TopologicalSpace.Opens X) (w : ℝ → ↥(closedForms n X))
    (L : RawForm n X) :
    SmoothLimitOn U (fun s ↦ (1 / s) • w s) L ↔
      SmoothLimitOn U (fun t ↦ Real.exp (-t) • w (Real.exp t - 1)) L := by
  constructor
  · intro h
    have hu : Tendsto (fun t ↦ Real.exp t - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ (-1) Real.tendsto_exp_atTop
    have hc : Tendsto (fun t ↦ 1 - (Real.exp t)⁻¹) atTop (𝓝 1) := by
      simpa using (Real.tendsto_exp_atTop.inv_tendsto_atTop.const_sub 1)
    apply (smooth_smul_comp h hu hc).congr
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hs := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
    rw [smul_smul, Real.exp_neg]
    congr 1
    field_simp
  · intro h
    have hu : Tendsto (fun s ↦ Real.log (1 + s)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
    have hc : Tendsto (fun s : ℝ ↦ 1 + s⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_zero.const_add (1 : ℝ))
    apply (smooth_smul_comp h hu hc).congr
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [smul_smul, Real.exp_neg, Real.exp_log (by positivity), add_sub_cancel_left]
    congr 1
    field_simp
    exact add_comm _ _

end KAWA
