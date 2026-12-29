module

import KAWAMass

import Mathlib.Util.AssertNoSorry

/-! # One smooth representative gives the local complex Hessian in every chart at the point -/

namespace KAWA.Mass
open Set Filter
open scoped Topology Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

example (ψ : X → ℝ) {s : Set X} (hs : IsOpen s)
    (hψ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ ψ s) (x : X) (hx : x ∈ s) :
    ∃ g : FunR, ψ =ᶠ[𝓝 x] g :=
  exists_smooth_germ ψ hs hψ x hx

example (ψ : X → ℝ) {s : Set X} (hs : IsOpen s)
    (hψ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ ψ s) (x : X) (hx : x ∈ s) :
    ∃ g : FunR, ψ =ᶠ[𝓝 x] g ∧ ∀ e : Chart n X, x ∈ e.val.source →
      (ddC n X g).val e (e.val x) =
        extDeriv (fun y => dC (Fin n) (fderiv ℝ (ψ ∘ e.val.symm) y)) (e.val x) := by
  obtain ⟨g, hg⟩ := exists_smooth_germ ψ hs hψ x hx
  refine ⟨g, hg, fun e he => ?_⟩
  have ht := (e.val.continuousAt_symm (e.val.map_source he)).tendsto
  rw [e.val.left_inv he] at ht
  have heq := hg.symm.comp_tendsto ht
  rw [ddC_apply g e (e.val.map_source he)]
  exact ((heq.fderiv (𝕜 := ℝ)).fun_comp (dC (Fin n))).extDeriv_eq

assert_no_sorry exists_smooth_germ

end KAWA.Mass
