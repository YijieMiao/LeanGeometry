module

import KAWALocus
import LeanGeometry.Geometry.Kahler.NefAndBig
import Mathlib.Util.AssertNoSorry

/-! # Pullbacks on a resolution and their smooth perturbations -/

noncomputable section
namespace KAWA.CT
open Set IsManifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1400000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {m n : ℕ} {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) Y] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  [T2Space Y] [CompactSpace Y] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms m Y)} {α : ↥(closedForms n X)}
local notation "P" => (Fin m → ℂ)
local notation "Q" => (Fin n → ℂ)
local notation "F" => C^ω⟮𝓘(ℂ,P), Y; 𝓘(ℂ,Q), X⟯

example (hb : IsKahler b) (f : C^ω⟮𝓘(ℂ, Fin m → ℂ), Y; 𝓘(ℂ, Fin n → ℂ), X⟯)
    {a : H11 n X} (ha : IsNef n X a) :
    IsNef m Y (holomorphicPullClass f a) :=
  holomorphicPullClass_nef hb f ha

example (hb : IsKahler b) (f : F) (ha : IsNef n X (classOf n X α)) :
    IsNef m Y (classOf m Y (holomorphicPull f α)) :=
  holomorphicPull_nef hb f ha

example (hb : IsKahler b) (f : F) (ha : IsNef n X (classOf n X α)) :
    ∀ δ : ℝ, 0 < δ → ∃ u : C^∞⟮𝓘(ℝ,P), Y; 𝓘(ℝ,ℝ), ℝ⟯,
      IsKahler (holomorphicPull f α + ddC m Y u + δ • b) :=
  (nef_iff m Y _ _ hb).mp (holomorphicPull_nef hb f ha)

example (hb : IsKahler b) (f : F) (ha : IsNef n X (classOf n X α))
    (hv : 0 < topPowerIntegral hb (holomorphicPull f α)) :
    IsNefAndBig hb (holomorphicPullClass f (classOf n X α)) := by
  rw [holomorphicPullClass_apply]
  exact (isNefAndBig_iff hb (holomorphicPull_nef hb f ha)).mpr hv

assert_no_sorry KAWA.CT.holomorphicPullClass_nef
assert_no_sorry KAWA.CT.holomorphicPull_nef
#print axioms KAWA.CT.holomorphicPullClass_nef
#print axioms KAWA.CT.holomorphicPull_nef

end KAWA.CT
