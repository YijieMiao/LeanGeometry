module

import KAWARegular
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.CT.Reviewer

open Set
open scoped Manifold ContDiff

variable {m n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [ChartedSpace (Fin m → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    {b : ↥(closedForms m Y)} {α p : ↥(closedForms n X)}
    {f : C^ω⟮𝓘(ℂ, Fin m → ℂ), Y; 𝓘(ℂ, Fin n → ℂ), X⟯}

example (hp : IsKahler p) (hb : IsKahler b) (nef : IsNef n X (classOf n X α)) :
    0 ≤ topPowerIntegral hb (holomorphicPull f α) :=
  nef_pull_nonnegative hp hb f nef

example [PreconnectedSpace Y] {V : Set X} {D : Set Y} {r : X → Y}
    (hp : IsKahler p) (hb : IsKahler b) (h : OverRegular V f D r)
    (nef : IsNef n X (classOf n X α)) :
    0 ≤ regularIntegral m V α :=
  regularIntegral_nef_nonnegative hp hb h nef

assert_no_sorry nef_pull_nonnegative
assert_no_sorry regularIntegral_nef_nonnegative
end KAWA.CT.Reviewer
