module

import SmoothRatio
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA
open Set Filter LeanGeometry
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {P Q X : Type*} {a b : Q → P} {d : Q → ℝ} {π : P → X} {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "G" => (holderGraph a b d)
local notation "H" => (holderGraph (π ∘ a) (π ∘ b) d)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
set_option maxHeartbeats 1500000

assert_no_sorry KAWA.smooth_log_at_variation
#print axioms KAWA.smooth_log_at_variation

example (hπ : Function.Surjective π)
    (A : P → M) (B : P → E →L[ℝ] M)
    {c : ℝ} (hc : 0 < c) (hd : ∀ p, c ≤ (A p).det.re)
    (ha : ∀ i j, ∃ u v : G, ∀ p, u.val.1 p = (A p i j).re ∧ v.val.1 p = (A p i j).im)
    (hb : ∀ i j, ∃ L S : E →L[ℝ] G, ∀ w p,
      (L w).val.1 p = (B p w i j).re ∧ (S w).val.1 p = (B p w i j).im)
    (F : E → H) (x : E) (hpos : ∀ p, (A p + B p x).PosDef)
    (he : ∀ᶠ y in 𝓝 x, ∀ p, (F y).val.1 (π p) =
      Real.log ((A p + B p y).det.re / (A p).det.re)) :
    ContDiffAt ℝ ∞ F x :=
  smooth_log_at_variation hπ A B hc hd ha hb F x hpos he

end KAWA
