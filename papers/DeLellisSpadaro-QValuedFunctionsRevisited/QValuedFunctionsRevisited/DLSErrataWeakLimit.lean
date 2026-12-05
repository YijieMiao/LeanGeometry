module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Tactic.Linarith

/-! # DLS errata, Lemma 1.1

Weak L² limits preserve a common almost-everywhere pointwise bound. This is
the functional-analytic step in the correction to the proof of Theorem 0.8.
-/

public section
noncomputable section
namespace BoundaryMinimizers
open MeasureTheory Set Filter Topology

private theorem weak_nonneg_cone {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    IsClosed (toWeakSpace ℝ (Lp ℝ 2 μ) '' Ici (0 : Lp ℝ 2 μ)) := by
  have hc : Convex ℝ (Ici (0 : Lp ℝ 2 μ)) := by
    intro f hf g hg a b ha hb _
    rw [mem_Ici, ← Lp.coeFn_nonneg]
    filter_upwards [(Lp.coeFn_nonneg f).mpr hf, (Lp.coeFn_nonneg g).mpr hg,
      Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g] with x hf' hg' h hs ht
    rw [h, Pi.add_apply, hs, ht]
    exact add_nonneg (mul_nonneg ha hf') (mul_nonneg hb hg')
  rw [← closure_eq_iff_isClosed, ← hc.toWeakSpace_closure ℝ, isClosed_Ici.closure_eq]

private theorem weak_limit_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → Lp ℝ 2 μ} {f : Lp ℝ 2 μ} (hF : ∀ n, 0 ≤ F n)
    (ht : Tendsto (fun n => toWeakSpace ℝ _ (F n)) atTop (𝓝 (toWeakSpace ℝ _ f))) :
    0 ≤ f := by
  obtain ⟨u,hu,he⟩ := (weak_nonneg_cone μ).mem_of_tendsto ht
    (Eventually.of_forall (fun n => ⟨F n,hF n,rfl⟩))
  exact (toWeakSpace ℝ (Lp ℝ 2 μ)).injective he ▸ hu

/-- Lemma 1.1 of the authors' errata, for every measure space. -/
theorem dls_errata_weak_limit_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {H G : ℕ → Lp ℝ 2 μ} {h g : Lp ℝ 2 μ}
    (hh : Tendsto (fun n => toWeakSpace ℝ _ (H n)) atTop (𝓝 (toWeakSpace ℝ _ h)))
    (hg : Tendsto (fun n => toWeakSpace ℝ _ (G n)) atTop (𝓝 (toWeakSpace ℝ _ g)))
    (hB : ∀ n, ∀ᵐ x ∂μ, |H n x| ≤ G n x) : ∀ᵐ x ∂μ, |h x| ≤ g x := by
  have h1 : 0 ≤ g-h := weak_limit_nonneg (fun n => by
    apply sub_nonneg.mpr
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [hB n] with x hx
    exact (le_abs_self _).trans hx)
    (by simpa only [map_sub] using hg.sub hh)
  have h2 : 0 ≤ g+h := weak_limit_nonneg (fun n => by
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [hB n, Lp.coeFn_add (G n) (H n)] with x hx heq
    rw [heq, Pi.add_apply, Pi.zero_apply]
    linarith [(abs_le.mp hx).1])
    (by simpa only [map_add] using hg.add hh)
  filter_upwards [(Lp.coeFn_le h g).mpr (sub_nonneg.mp h1), (Lp.coeFn_nonneg _).mpr h2,
    Lp.coeFn_add g h] with x h1 h2 h3
  rw [h3, Pi.add_apply, Pi.zero_apply] at h2
  exact abs_le.mpr ⟨by linarith,h1⟩

end BoundaryMinimizers
