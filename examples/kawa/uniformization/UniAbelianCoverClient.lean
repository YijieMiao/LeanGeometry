import UniAbelianCover
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.Uni

assert_no_sorry KAWA.Uni.unitOpenDisk
#print axioms KAWA.Uni.unitOpenDisk
assert_no_sorry KAWA.Uni.fiber_max
#print axioms KAWA.Uni.fiber_max
assert_no_sorry KAWA.Uni.diskExtend
#print axioms KAWA.Uni.diskExtend
assert_no_sorry KAWA.Uni.diskExtend_apply
#print axioms KAWA.Uni.diskExtend_apply
assert_no_sorry KAWA.Uni.diskExtend_maps
#print axioms KAWA.Uni.diskExtend_maps
assert_no_sorry KAWA.Uni.diskExtend_diff
#print axioms KAWA.Uni.diskExtend_diff
assert_no_sorry KAWA.Uni.disk_isometry
#print axioms KAWA.Uni.disk_isometry
assert_no_sorry KAWA.Uni.disk_displacement_identity
#print axioms KAWA.Uni.disk_displacement_identity
assert_no_sorry KAWA.Uni.disk_deck_identity
#print axioms KAWA.Uni.disk_deck_identity
assert_no_sorry KAWA.Uni.no_abelian_disk_cover
#print axioms KAWA.Uni.no_abelian_disk_cover

open Set Metric
open scoped Manifold ContDiff
local notation "J" => 𝓘(ℂ)
local notation "U" => unitOpenDisk
local notation "D" => ball (0 : ℂ) 1

example (f : ↥U → ↥U) (hf : ContMDiff J J ω f) :
    MapsTo (diskExtend f) D D ∧ DifferentiableOn ℂ (diskExtend f) D ∧
    ∀ x : ↥U, diskExtend f x = (f x : ℂ) :=
  ⟨diskExtend_maps f,diskExtend_diff hf,diskExtend_apply f⟩

example (g : Diffeomorph J J ↥U ↥U ω) (z w : ↥U) :
    separation (g z) (g w) = separation z w := disk_isometry g z w

example (g : Diffeomorph J J ↥U ↥U ω)
    (c : ℝ) (hc : c < 1) (h : ∀ z : ↥U, separation z (g z) ≤ c) :
    ∀ z : ↥U, g z = z := disk_displacement_identity g hc h

variable {M X Γ : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [TopologicalSpace X]
  [CompactSpace X] (p : M → X) (hp : Topology.IsQuotientMap p)
  (deck : Γ → Diffeomorph J J M M ω)
  (ht : ∀ x y, p x = p y → ∃ γ, deck γ x = y)
  (hc : ∀ γ δ x, deck γ (deck δ x) = deck δ (deck γ x))
  (e : Diffeomorph J J M ↥U ω)

include hp in
example [Nonempty M] {u : M → ℝ} (hu : Continuous u)
    (h : ∀ x y, p x = p y → u x = u y) : ∃ z : M, ∀ x, u x ≤ u z :=
  fiber_max hp hu h

include hp ht hc e in
example (γ : Γ) (x : M) : deck γ x = x :=
  disk_deck_identity p hp deck ht hc e γ x

include hp ht hc e in
example : False := no_abelian_disk_cover p hp deck ht hc e

end KAWA.Uni
