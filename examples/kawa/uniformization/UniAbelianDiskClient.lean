import UniAbelianDisk
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.Uni

assert_no_sorry KAWA.Uni.separation
#print axioms KAWA.Uni.separation
assert_no_sorry KAWA.Uni.separation_lt_one
#print axioms KAWA.Uni.separation_lt_one
assert_no_sorry KAWA.Uni.separation_nonincreasing
#print axioms KAWA.Uni.separation_nonincreasing
assert_no_sorry KAWA.Uni.separation_preserved
#print axioms KAWA.Uni.separation_preserved
assert_no_sorry KAWA.Uni.difference_le
#print axioms KAWA.Uni.difference_le
assert_no_sorry KAWA.Uni.disk_identity
#print axioms KAWA.Uni.disk_identity

open Set Metric
open scoped ComplexConjugate
local notation "D" => ball (0 : ℂ) 1

example {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D) :
    ‖w - z‖ / ‖1 - conj z * w‖ < 1 :=
  separation_lt_one hz hw

example {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hm : MapsTo f D D)
    {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D) :
    separation (f z) (f w) ≤ separation z w :=
  separation_nonincreasing hf hm hz hw

example {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f D)
    (hg : DifferentiableOn ℂ g D) (hm : MapsTo f D D) (hn : MapsTo g D D)
    (hi : LeftInvOn g f D) {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D) :
    separation (f z) (f w) = separation z w :=
  separation_preserved hf hg hm hn hi hz hw

example {c : ℝ} (hc : c < 1) {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D)
    (h : ‖w - z‖ / ‖1 - conj z * w‖ ≤ c) : ‖w - z‖ ≤ c * (1 - ‖z‖ ^ 2) / (1 - c) :=
  difference_le hc hz hw h

example (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f D) (hm : MapsTo f D D)
    (c : ℝ) (hc : c < 1) (h : ∀ z ∈ D, ‖f z - z‖ / ‖1 - conj z * f z‖ ≤ c) :
    ∀ z ∈ D, f z = z :=
  fun _ hz ↦ disk_identity hf hm hc h hz

end KAWA.Uni
