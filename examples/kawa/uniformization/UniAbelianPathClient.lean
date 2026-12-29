import UniAbelianPath
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.Uni

assert_no_sorry KAWA.Uni.noncompact_path_cover
#print axioms KAWA.Uni.noncompact_path_cover
assert_no_sorry KAWA.Uni.path_cover_no_compact
#print axioms KAWA.Uni.path_cover_no_compact
assert_no_sorry KAWA.Uni.torus_no_sphere
#print axioms KAWA.Uni.torus_no_sphere
assert_no_sorry KAWA.Uni.path_cover_no_disk
#print axioms KAWA.Uni.path_cover_no_disk
assert_no_sorry KAWA.Uni.torus_no_disk
#print axioms KAWA.Uni.torus_no_disk

open RiemannDynamics
open scoped Manifold ContDiff
local notation "J" => 𝓘(ℂ)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

example [T2Space X] (x : X) (h : Infinite (Path.Homotopic.Quotient x x)) :
    NoncompactSpace (PathCover x) := noncompact_path_cover x h

example [T2Space X] {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] [CompactSpace Y] (x : X) (h : Infinite (Path.Homotopic.Quotient x x)) :
    ¬ Nonempty (Diffeomorph J J (PathCover x) Y ω) := path_cover_no_compact x h

example [IsManifold J ω X] [CompactSpace X] [PathConnectedSpace X] (x : X)
    (hc : ∀ γ δ : Path.Homotopic.Quotient x x, γ.trans δ = δ.trans γ) :
    ¬ Nonempty (Diffeomorph J J (PathCover x) ↥unitOpenDisk ω) := path_cover_no_disk x hc

example [IsManifold J ω X] (e : X ≃ₜ Circle × Circle) (x : X) :
    ¬ Nonempty (Diffeomorph J J (PathCover x) ↥unitOpenDisk ω) ∧
    ¬ Nonempty (Diffeomorph J J (PathCover x) (OnePoint ℂ) ω) :=
  ⟨torus_no_disk e x,torus_no_sphere e x⟩

end KAWA.Uni
