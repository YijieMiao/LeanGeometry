module

public import PotentialIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import LeanGeometry.KahlerRicciFlow.InitialJets

/-!
# Smooth families of time derivatives

KAWA §3.4, (3.14). Use time derivatives within the half-open interval
to retain the right derivatives at zero. Bundle the slices as global
smooth functions, so the spatial estimates apply at every order.
-/

public section
namespace KAWA

open Set Filter
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

theorem smooth_time_derivative {φ : ℝ → FunR} {S : ℝ}
    (hf : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) S) (j : ℕ) :
    ∃ ψ : ℝ → FunR, SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) S ∧
      ∀ t ∈ Ico 0 S, ∀ x, ψ t x = iteratedDerivWithin j (fun s ↦ φ s x) (Ico 0 S) t := by
  let g := fun p : X × ℝ ↦ iteratedDerivWithin j (fun s ↦ φ s p.1) (Ico 0 S) p.2
  have hg : SmoothScalarFamily (n := n) g S :=
    fun e ↦ (hf e).iteratedDerivWithin_time (uniqueDiffOn_Ico _ _) j
  let ψ : ℝ → FunR := fun t ↦ if ht : t ∈ Ico 0 S then
    ⟨fun x ↦ g (x,t), hg.contMDiff_slice ht⟩ else 0
  have hψ (t : ℝ) (ht : t ∈ Ico 0 S) (x : X) : ψ t x = g (x,t) := by
    have he : ψ t = ⟨fun y ↦ g (y,t), hg.contMDiff_slice ht⟩ := dite_eq_left ht
    exact congrArg (fun u : FunR ↦ u x) he
  refine ⟨ψ,?_,hψ⟩
  intro e t z ht hz
  obtain ⟨G,hG,he⟩ := hg e t z ht hz
  refine ⟨G,hG,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with p hp hp'
  exact (hψ _ hp'.1 _).trans hp

end KAWA
