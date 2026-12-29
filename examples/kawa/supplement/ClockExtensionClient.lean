module

import ClockExtension
import Mathlib.Util.AssertNoSorry

open Set
open scoped NNReal
open DifferentialGeometry.Analysis.Schauder

namespace KAWA.Cutoff
variable {V : Type*} [NormedAddCommGroup V] {τ α : ℝ≥0}

assert_no_sorry KAWA.Cutoff.Controlled.retime
#print axioms KAWA.Cutoff.Controlled.retime
assert_no_sorry KAWA.Cutoff.exists_clock_extension
#print axioms KAWA.Cutoff.exists_clock_extension

example {F : Type*} [NormedAddCommGroup F] {E : ℝ≥0}
    {Q : Set V} {v : ℝ → V → F} {σ : ℝ → ℝ}
    (hv : Controlled α E (parabolicCylinder (Icc 0 (τ : ℝ)) Q) (fun p ↦ v p.time p.space))
    (hm : MapsTo σ (Icc 0 1) (Icc 0 (τ : ℝ))) (hl : LipschitzWith 1 σ) :
    Controlled α E (parabolicCylinder (Icc 0 1) Q) (fun p ↦ v (σ p.time) p.space) :=
  hv.retime hm hl

example (x : V) (r : ℝ≥0) (hτ : 0 < τ) (h1 : τ ≤ 1) (ha : α ≤ 1) :
    ∃ σ d : ℝ → ℝ, MapsTo σ (Icc 0 1) (Icc 0 (τ : ℝ)) ∧
      EqOn σ id (Icc 0 (↑(τ/2 : ℝ≥0) : ℝ)) ∧
      LipschitzWith 1 σ ∧ (∀ t, HasDerivAt σ (d t) t) ∧
      ∃ C : ℝ≥0, ∀ E : ℝ≥0, ∀ v : ℝ → V → ℝ,
        Controlled α E (cylinder x r τ) (fun p ↦ v p.time p.space) →
        Controlled α (C*E) (cylinder x r 1) (fun p ↦ d p.time * v (σ p.time) p.space) :=
  exists_clock_extension x r hτ h1 ha

-- Extend a scalar function and its actual time derivative together.
example (x : V) (r : ℝ≥0) (hτ : 0 < τ) (h1 : τ ≤ 1) (ha : α ≤ 1) :
    ∃ C : ℝ≥0, ∀ E : ℝ≥0, ∀ u v : ℝ → V → ℝ,
      (∀ t ∈ Icc 0 (τ : ℝ), ∀ z ∈ Metric.closedBall x (r : ℝ),
        HasDerivWithinAt (fun s ↦ u s z) (v t z) (Icc 0 (τ : ℝ)) t) →
      Controlled α E (cylinder x r τ) (fun p ↦ v p.time p.space) →
      ∃ w g : ℝ → V → ℝ,
        EqOn w u (Icc 0 (↑(τ/2 : ℝ≥0) : ℝ)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.closedBall x (r : ℝ),
          HasDerivWithinAt (fun s ↦ w s z) (g t z) (Icc 0 1) t) ∧
        Controlled α (C*E) (cylinder x r 1) (fun p ↦ g p.time p.space) := by
  obtain ⟨σ, d, hm, he, _, hd, C, hC⟩ := exists_clock_extension x r hτ h1 ha
  refine ⟨C, fun E u v hu hv ↦
    ⟨u ∘ σ, fun t z ↦ d t * v (σ t) z, ?_, ?_, hC E v hv⟩⟩
  · exact fun _ ht ↦ congrArg u (he ht)
  · intro t ht z hz
    exact (hu _ (hm ht) z hz).scomp t (hd t).hasDerivWithinAt hm

end KAWA.Cutoff
