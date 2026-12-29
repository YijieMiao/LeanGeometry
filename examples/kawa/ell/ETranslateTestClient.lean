module

import ETranslateTest
import Mathlib.Util.AssertNoSorry

/-! # Differentiating at zero translation uses one fixed support -/

section
noncomputable section
namespace KAWA.Elliptic
open Set Filter MeasureTheory DifferentialGeometry.Analysis.Schauder
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 5

variable {n l : ℕ} {α ε lam : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "W" => EuclideanSpace ℝ (Fin l)
local notation "P" => (E →L[ℝ] W)
variable {U : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
  {Ψ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin l)) → ℝ}

example (ho : IsOpen U) (A : E → P →L[ℝ] ℝ) (g : W)
    (hw : ∀ ζ : E → W, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U →
      (∫ x in U, A x (fderiv ℝ ζ x)) = -(∫ x in U, ⟪ζ x, g⟫_ℝ))
    (ζ : E → W) (hz : ContDiff ℝ 1 ζ) (hc : HasCompactSupport ζ) (hs : tsupport ζ ⊆ U) :
    ∀ᶠ v : E in 𝓝 0, (∀ x ∈ tsupport ζ, v + x ∈ U) ∧
      (∫ x in tsupport ζ, A (v + x) (fderiv ℝ ζ x)) = -(∫ x in U, ⟪ζ x,g⟫_ℝ) :=
  translated_test ho A g hw ζ hz hc hs

example (ho : IsOpen U) (A : E → P →L[ℝ] ℝ) (g : W)
    (hw : ∀ ζ : E → W, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U →
      (∫ x in U, A x (fderiv ℝ ζ x)) = -(∫ x in U, ⟪ζ x, g⟫_ℝ))
    (ζ : E → W) (hz : ContDiff ℝ 1 ζ) (hc : HasCompactSupport ζ) (hs : tsupport ζ ⊆ U) :
    (fun v ↦ ∫ x in tsupport ζ, A (v + x) (fderiv ℝ ζ x)) =ᶠ[𝓝 (0 : E)]
      (fun _ ↦ ∫ x in tsupport ζ, A x (fderiv ℝ ζ x)) := by
  have h := translated_test ho A g hw ζ hz hc hs
  have h0 := h.self_of_nhds.2
  simp only [zero_add] at h0
  exact h.mono fun _ hv ↦ hv.2.trans h0.symm

assert_no_sorry KAWA.Elliptic.translated_test
#print axioms KAWA.Elliptic.translated_test

end KAWA.Elliptic
