module

import KAWAMass

import Mathlib.Util.AssertNoSorry

/-! # A strict metric bound gives strictly positive local approximations -/

namespace KAWA.Mass
open MeasureTheory Filter Set Matrix Complex
open scoped Topology Manifold ContDiff Distributions

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "W" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}

example (hp : IsKahler p) (α : ↥(closedForms n X))
    (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ action hp α u L)
    (t : ℝ) (ht : ∀ L ∈ tests n X, t * pair hp L p ≤ action hp α u L)
    (a : X) {K : Set V} (hK : IsCompact K) (hΩ : K ⊆ (achart V a).val.target) :
    ∃ F : ℕ → V → W,
      (∀ i, ∀ z ∈ (achart V a).val.target, ContDiffAt ℝ ∞ (F i) z) ∧
      (∀ i, ∀ z ∈ (achart V a).val.target, ∀ v w,
        F i z ![I • v, I • w] = F i z ![v, w]) ∧
      (∀ i, ∀ z ∈ K, extDeriv (F i) z = 0) ∧
      (∀ i, ∀ z ∈ (achart V a).val.target, ∀ v,
        t * p.val (achart V a) z ![v, I • v] ≤ F i z ![v, I • v]) ∧
      ∀ φ : 𝓓(domain (achart V a), ℝ), tsupport φ ⊆ K → ∀ v : Fin 2 → V,
        Tendsto (fun i => ∫ z, φ z * F i z v ∂coordHaar n) atTop
          (𝓝 ((chartCurrent hp (achart V a) (action hp α u) hT).act φ v)) :=
  exists_chart_regularization hp α u hT t ht a hK hΩ

example (hp : IsKahler p) (α : ↥(closedForms n X))
    (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ action hp α u L)
    (t : ℝ) (ht₀ : 0 < t) (ht : ∀ L ∈ tests n X, t * pair hp L p ≤ action hp α u L)
    (a : X) {K : Set V} (hK : IsCompact K) (hΩ : K ⊆ (achart V a).val.target) :
    ∃ F : ℕ → V → W,
      (∀ i, ∀ z ∈ K, extDeriv (F i) z = 0) ∧
      (∀ i, ∀ z ∈ (achart V a).val.target, ∀ v : V, v ≠ 0 → 0 < F i z ![v, I • v]) ∧
      ∀ φ : 𝓓(domain (achart V a), ℝ), tsupport φ ⊆ K → ∀ v : Fin 2 → V,
        Tendsto (fun i => ∫ z, φ z * F i z v ∂coordHaar n) atTop
          (𝓝 ((chartCurrent hp (achart V a) (action hp α u) hT).act φ v)) := by
  obtain ⟨F, _, _, hclosed, hlower, hlim⟩ :=
    exists_chart_regularization hp α u hT t ht a hK hΩ
  refine ⟨F, hclosed, fun i z hz v hv => ?_, hlim⟩
  exact lt_of_lt_of_le (mul_pos ht₀ (hp _ z hz v hv)) (hlower i z hz v)

assert_no_sorry exists_chart_regularization

end KAWA.Mass
