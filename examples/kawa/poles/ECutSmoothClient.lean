module

import ECutSmooth
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Linarith

/-! # Smooth gluing with the original germ above the transition interval -/

noncomputable section
namespace KAWA.CT
open Filter
open scoped Manifold Topology ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "J" => 𝓘(ℝ, Fin n → ℂ)
local notation "S" => C^∞⟮J, X; 𝓘(ℝ,ℝ), ℝ⟯

example {ψ : X → WithBot ℝ} (hu : UpperSemicontinuous ψ)
    (hf : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt J 𝓘(ℝ,ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x)
    {σ : ℝ → ℝ} (hs : ContDiff ℝ ∞ σ) (hz : ∀ x, x ≤ 0 → σ x = 0)
    (v : S) (b : ℝ) :
    ∃ h : S, (∀ x, ψ x = ⊥ → ∀ᶠ y in 𝓝 x, h y = 0) ∧
      ∀ x, ψ x ≠ ⊥ → ∀ᶠ y in 𝓝 x, h y = σ ((ψ y).unbotD 0 - v y + b) :=
  smooth_cut_potential hu hf hs hz v b

example {ψ : X → WithBot ℝ} (hu : UpperSemicontinuous ψ)
    (hf : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt J 𝓘(ℝ,ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x)
    (v : S) (b : ℝ) :
    ∃ (w : S) (c : ℝ), (∀ x, ψ x = ⊥ → ∀ᶠ y in 𝓝 x, w y = v y) ∧
      ∀ x, ψ x ≠ ⊥ → 1 < (ψ x).unbotD 0 - v x + b →
        ∀ᶠ y in 𝓝 x, w y = (ψ y).unbotD 0 + b + c := by
  obtain ⟨χ,hs,_,_,_,hz,hd⟩ := exists_convex_cut
  obtain ⟨c,hc⟩ := convex_cut_tail hs hd
  obtain ⟨g,hg,hg'⟩ := smooth_cut_potential hu hf hs hz v b
  refine ⟨v + g,c,fun x hx ↦ ?_,fun x hx h ↦ ?_⟩
  · filter_upwards [hg x hx] with y hy
    change v y + g y = v y
    rw [hy,add_zero]
  · have hcont : ContinuousAt (fun y ↦ (ψ y).unbotD 0 - v y + b) x :=
      ((hf x hx).2.continuousAt.sub (v.contMDiff x).continuousAt).add continuousAt_const
    filter_upwards [hg' x hx,hcont.eventually (lt_mem_nhds h)] with y hy hy'
    change v y + g y = _
    rw [hy,hc _ (le_of_lt hy')]
    linarith

assert_no_sorry KAWA.CT.smooth_cut_potential
#print axioms KAWA.CT.smooth_cut_potential

end KAWA.CT
