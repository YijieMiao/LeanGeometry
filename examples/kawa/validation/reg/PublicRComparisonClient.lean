module

import KAWARegular

import Mathlib.Util.AssertNoSorry

/-! # Compare two independently supplied resolutions and two representatives -/

noncomputable section
namespace KAWA.CT
open Set
open scoped ContDiff Manifold
set_option maxHeartbeats 2000000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {m n : ℕ} {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace (Fin n → ℂ) X] [ChartedSpace (Fin m → ℂ) Y] [ChartedSpace (Fin m → ℂ) Z]
  [IsManifold 𝓘(ℂ,Fin n → ℂ) ω X] [IsManifold 𝓘(ℂ,Fin m → ℂ) ω Y]
  [IsManifold 𝓘(ℂ,Fin m → ℂ) ω Z] [CompactSpace X]
  [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y]
  [T2Space Z] [CompactSpace Z] [PreconnectedSpace Z]
  {V : Set X} {D : Set Y} {B : Set Z} {r : X → Y} {s : X → Z}
  {b : ↥(closedForms m Y)} {c : ↥(closedForms m Z)}
  {α β : ↥(closedForms n X)}

example (hb : IsKahler b) (hc : IsKahler c)
    {f : C^ω⟮𝓘(ℂ,Fin m → ℂ), Y; 𝓘(ℂ,Fin n → ℂ), X⟯}
    {g : C^ω⟮𝓘(ℂ,Fin m → ℂ), Z; 𝓘(ℂ,Fin n → ℂ), X⟯}
    (hf : OverRegular V f D r) (hg : OverRegular V g B s)
    (he : classOf n X α = classOf n X β) :
    topPowerIntegral hb (holomorphicPull f α) = topPowerIntegral hc (holomorphicPull g β) := by
  rw [← integral_on_resolution hb α hf,← integral_on_resolution hc β hg]
  exact regularIntegral_class hb hf he

assert_no_sorry KAWA.CT.nef_pull_nonnegative
assert_no_sorry KAWA.CT.regularIntegral_nef_nonnegative
assert_no_sorry KAWA.CT.degree_comparison
assert_no_sorry KAWA.CT.integral_on_resolution
assert_no_sorry KAWA.CT.integral_every_partition
assert_no_sorry KAWA.CT.singular_of_regular_zero
assert_no_sorry KAWA.CT.immersion_off_exceptional

end KAWA.CT
