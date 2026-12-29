module

import KAWAYau

import Mathlib.Util.AssertNoSorry

/-! Strict contact points from either side. -/

open KAWA.Yau Filter
open scoped Topology
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

assert_no_sorry KAWA.Yau.strict_max_limit

example (x : X) (u : ℕ → X → ℝ) (f : X → ℝ)
    (hc : ∀ i, Continuous (u i)) (hf : Continuous f)
    (ht : TendstoUniformly u f atTop) (hmax : ∀ᶠ y in 𝓝[≠] x, f y < f x) :
    ∃ v : ℕ → X, Tendsto v atTop (𝓝 x) ∧ ∀ᶠ i in atTop, IsLocalMax (u i) (v i) :=
  strict_max_limit x u f hc hf ht hmax

example (x : X) (u : ℕ → X → ℝ) (f : X → ℝ)
    (hc : ∀ i, Continuous (u i)) (hf : Continuous f)
    (ht : TendstoUniformly u f atTop) (hmin : ∀ᶠ y in 𝓝[≠] x, f x < f y) :
    ∃ v : ℕ → X, Tendsto v atTop (𝓝 x) ∧ ∀ᶠ i in atTop, IsLocalMin (u i) (v i) := by
  have ht' : TendstoUniformly (fun i y ↦ -u i y) (fun y ↦ -f y) atTop := by
    rw [Metric.tendstoUniformly_iff] at ht ⊢
    exact fun ε hε ↦ (ht ε hε).mono fun i hi y ↦ by
      simpa only [Real.dist_eq,neg_sub_neg,abs_sub_comm] using hi y
  obtain ⟨v,hv,hm⟩ := strict_max_limit x _ _ (fun i ↦ (hc i).neg) hf.neg ht'
    (hmin.mono fun _ hy ↦ neg_lt_neg hy)
  exact ⟨v,hv,hm.mono fun _ h ↦ by simpa using h.neg⟩
