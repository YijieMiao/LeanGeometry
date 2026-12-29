module

import MixedFrameBound
import MixedFrameType
import Mathlib.Util.AssertNoSorry

/-! # Complex projection and contraction from the public imports -/

noncomputable section
namespace KAWA.RealChart.MixedFrameTests

assert_no_sorry KAWA.RealChart.mixedWeight
#print axioms KAWA.RealChart.mixedWeight
assert_no_sorry KAWA.RealChart.mixedComponent
#print axioms KAWA.RealChart.mixedComponent
assert_no_sorry KAWA.RealChart.mixedComponent_apply
#print axioms KAWA.RealChart.mixedComponent_apply
assert_no_sorry KAWA.RealChart.mixedFrameNorm
#print axioms KAWA.RealChart.mixedFrameNorm
assert_no_sorry KAWA.RealChart.mixedNorm
#print axioms KAWA.RealChart.mixedNorm
assert_no_sorry KAWA.RealChart.mixedFrameNorm_le
#print axioms KAWA.RealChart.mixedFrameNorm_le
assert_no_sorry KAWA.RealChart.mixedNorm_le
#print axioms KAWA.RealChart.mixedNorm_le
assert_no_sorry KAWA.RealChart.mixedComponent_update_J
#print axioms KAWA.RealChart.mixedComponent_update_J
assert_no_sorry KAWA.RealChart.sum_mixedComponent
#print axioms KAWA.RealChart.sum_mixedComponent

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {r : ℕ} {A : V →L[ℝ] V} {g : V →L[ℝ] V →L[ℝ] ℝ}
  (τ : Fin r → Bool) (S : V [×r]→L[ℝ] ℝ)

example (s : Bool) : mixedWeight s false = 1 / 2 := rfl
example : mixedWeight true true = -Complex.I / 2 := rfl
example : mixedWeight false true = Complex.I / 2 := rfl
example : V [×r]→L[ℝ] ℂ := mixedComponent A τ S

example (v : Fin r → V) :
    mixedComponent A τ S v =
      ∑ q : Fin r → Bool, (∏ j, mixedWeight (τ j) (q j)) *
        (S (fun j ↦ if q j then A (v j) else v j) : ℂ) :=
  mixedComponent_apply A τ S v

example (v : Fin r → V) (j : Fin r) (h : ∀ u, A (A u) = -u) :
    mixedComponent A τ S (Function.update v j (A (v j))) =
      (if τ j then Complex.I else -Complex.I) * mixedComponent A τ S v :=
  mixedComponent_update_J h τ S v j

example (v : Fin r → V) :
    (∑ q : Fin r → Bool, mixedComponent A q S v) = (S v : ℂ) :=
  sum_mixedComponent A S v

variable [FiniteDimensional ℝ V]
local notation "I" => Fin (Module.finrank ℝ V)

example (f : Module.Basis I ℝ V) :
    mixedFrameNorm f A τ S = Real.sqrt (∑ a : Fin r → I,
      ‖mixedComponent A τ S (fun j ↦ f (a j))‖ ^ 2) := rfl

example (hp : ∀ u ≠ 0, 0 < g u u) (f : Module.Basis I ℝ V)
    (hf : ∀ i j, g (f i) (f j) = if i = j then 1 else 0)
    (hi : ∀ u v, g (A u) (A v) = g u v) (hs : ∀ u, A (A u) = -u) :
    Real.sqrt (∑ a : Fin r → I, ‖mixedComponent A τ S (fun j ↦ f (a j))‖ ^ 2) ≤
      Real.sqrt (∑ a : Fin r → I, S (fun j ↦ f (a j)) ^ 2) :=
  mixedFrameNorm_le hp f hf hi hs τ S

example (h : ∀ u v, g u v = g v u) (hp : ∀ u ≠ 0, 0 < g u u)
    (hi : ∀ u v, g (A u) (A v) = g u v) (hs : ∀ u, A (A u) = -u) :
    mixedNorm g A τ S ≤ metricNorm g S :=
  mixedNorm_le h hp hi hs τ S

example {k : ℕ} (W : V [×(k+2)]→L[ℝ] ℝ)
    (h : ∀ u v, g u v = g v u) (hp : ∀ u ≠ 0, 0 < g u u)
    (hi : ∀ u v, g (A u) (A v) = g u v) (hs : ∀ u, A (A u) = -u)
    {M : ℝ} (hM : metricNorm g W ≤ M) (q : Fin k → Bool) :
    mixedNorm g A (Fin.append q ![true,false]) W ≤ M :=
  (mixedNorm_le h hp hi hs _ W).trans hM

end KAWA.RealChart.MixedFrameTests
