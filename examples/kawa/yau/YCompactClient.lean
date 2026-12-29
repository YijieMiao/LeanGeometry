module

import YCompact
import Mathlib.Util.AssertNoSorry

/-! Uniform convergence preserves the fixed-point normalization. -/

open Filter KAWA.Yau
open scoped Topology
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
assert_no_sorry KAWA.Yau.subseq_of_equicontinuous

example (u : ℕ → X → ℝ) (hc : ∀ i, Continuous (u i)) (he : Equicontinuous u)
    (C : ℝ) (hb : ∀ i x, |u i x| ≤ C) :
    ∃ (f : X → ℝ) (φ : ℕ → ℕ), Continuous f ∧ StrictMono φ ∧
      TendstoUniformly (fun i ↦ u (φ i)) f atTop :=
  subseq_of_equicontinuous u hc he C hb

example (u : ℕ → X → ℝ) (hc : ∀ i, Continuous (u i)) (he : Equicontinuous u)
    (C : ℝ) (hb : ∀ i x, |u i x| ≤ C) (x₀ : X) (hx : ∀ i, u i x₀ = 0) :
    ∃ (f : X → ℝ) (φ : ℕ → ℕ), Continuous f ∧ StrictMono φ ∧ f x₀ = 0 ∧
      TendstoUniformly (fun i ↦ u (φ i)) f atTop := by
  obtain ⟨f,φ,hf,hφ,ht⟩ := subseq_of_equicontinuous u hc he C hb
  have hz : Tendsto (fun i ↦ u (φ i) x₀) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun i ↦ (hx (φ i)).symm)
  exact ⟨f,φ,hf,hφ,tendsto_nhds_unique (ht.tendsto_at x₀) hz,ht⟩
