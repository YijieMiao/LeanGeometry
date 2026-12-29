module

import RuledPunctured
import Mathlib.Util.AssertNoSorry

open KAWA.Ruled
open scoped ContDiff
local notation "V" => (Fin 2 → ℂ)

assert_no_sorry KAWA.Ruled.punctured_primitive
assert_no_sorry KAWA.Ruled.punctured_smooth_primitive

example (β : V → V →L[ℝ] ℝ) (hs : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ β z)
    (h : ∀ z, z ≠ 0 → ∀ u v, fderiv ℝ β z u v = fderiv ℝ β z v u) :
    ∃ f : V → ℝ, ∀ z, z ≠ 0 → HasFDerivAt f (β z) z :=
  punctured_primitive β hs h

example (β : V → V →L[ℝ] ℝ) (hs : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ β z)
    (h : ∀ z, z ≠ 0 → ∀ u v, fderiv ℝ β z u v = fderiv ℝ β z v u) :
    ∃ f : V → ℝ, ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ f z ∧
      ∀ v, fderiv ℝ f z v = β z v := by
  obtain ⟨f,hf⟩ := punctured_smooth_primitive β hs h
  exact ⟨f,fun z hz ↦ ⟨(hf z hz).1,fun v ↦ by rw [(hf z hz).2.fderiv]⟩⟩
