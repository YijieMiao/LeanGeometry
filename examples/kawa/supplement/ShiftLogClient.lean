module

public import ShiftLog
import Mathlib.Util.AssertNoSorry

/-!
# Independent clients of logarithmic ratios and positivity

The matrix data in the last example are continuous on a compact set
only at the reference parameter. The entry lifts may be nonlinear.
-/

namespace LeanGeometry.holderGraph
open Filter Set
open scoped Topology ContDiff ComplexOrder

variable {P Q : Type*} {a b : Q → P} {d : Q → ℝ} {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}
local notation "G" => (holderGraph a b d)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

assert_no_sorry exists_shift_log
#print axioms exists_shift_log
assert_no_sorry eventually_shift_posDef
#print axioms eventually_shift_posDef
assert_no_sorry exists_shift_log_posDef
#print axioms exists_shift_log_posDef

example (A B : E → P → M)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ p, c ≤ (A x₀ p).det.re ∧ c ≤ (B x₀ p).det.re)
    (hA : ∀ i j,
      (∃ u : E → G, ContDiffAt ℝ ∞ u x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = (A x p i j).re) ∧
      (∃ v : E → G, ContDiffAt ℝ ∞ v x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (v x).val.1 p = (A x p i j).im))
    (hB : ∀ i j,
      (∃ u : E → G, ContDiffAt ℝ ∞ u x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = (B x p i j).re) ∧
      (∃ v : E → G, ContDiffAt ℝ ∞ v x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (v x).val.1 p = (B x p i j).im)) :
    ∃ F : E → G, ContDiffAt ℝ ∞ F x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, 0 < (A x p).det.re ∧ 0 < (B x p).det.re ∧
        (F x).val.1 p = Real.log ((B x p).det.re / (A x p).det.re) :=
  exists_shift_log A B h hA hB

omit [NormedSpace ℝ E] in
example (A : E → P → M)
    (hc : IsCompact (range (A x₀))) (hp : ∀ p, (A x₀ p).PosDef)
    (hh : ∀ᶠ x in 𝓝 x₀, ∀ p, (A x p).IsHermitian)
    (hA : ∀ i j,
      (∃ u : E → G, ContinuousAt u x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = (A x p i j).re) ∧
      (∃ v : E → G, ContinuousAt v x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (v x).val.1 p = (A x p i j).im)) :
    ∀ᶠ x in 𝓝 x₀, ∀ p, (A x p).PosDef :=
  eventually_shift_posDef A hc hp hh hA

example (A B : E → P → M)
    (hAc : IsCompact (range (A x₀))) (hBc : IsCompact (range (B x₀)))
    (hAp : ∀ p, (A x₀ p).PosDef) (hBp : ∀ p, (B x₀ p).PosDef)
    (hAh : ∀ᶠ x in 𝓝 x₀, ∀ p, (A x p).IsHermitian)
    (hBh : ∀ᶠ x in 𝓝 x₀, ∀ p, (B x p).IsHermitian)
    (hA : ∀ i j,
      (∃ u : E → G, ContDiffAt ℝ ∞ u x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = (A x p i j).re) ∧
      (∃ v : E → G, ContDiffAt ℝ ∞ v x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (v x).val.1 p = (A x p i j).im))
    (hB : ∀ i j,
      (∃ u : E → G, ContDiffAt ℝ ∞ u x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = (B x p i j).re) ∧
      (∃ v : E → G, ContDiffAt ℝ ∞ v x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (v x).val.1 p = (B x p i j).im)) :
    ∃ F : E → G, ContDiffAt ℝ ∞ F x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, (A x p).PosDef ∧ (B x p).PosDef ∧
        (F x).val.1 p = Real.log ((B x p).det.re / (A x p).det.re) :=
  exists_shift_log_posDef A B hAc hBc hAp hBp hAh hBh hA hB

example [TopologicalSpace P] [CompactSpace P] (A B : E → P → M)
    (hA : Continuous (A x₀)) (hB : Continuous (B x₀))
    (hpos : ∀ p, (A x₀ p).PosDef ∧ (B x₀ p).PosDef)
    (hherm : ∀ᶠ x in 𝓝 x₀, ∀ p, (A x p).IsHermitian ∧ (B x p).IsHermitian)
    (ha : ∀ i j, ∃ u v : E → G, ContDiffAt ℝ ∞ u x₀ ∧ ContDiffAt ℝ ∞ v x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = (A x p i j).re ∧ (v x).val.1 p = (A x p i j).im)
    (hb : ∀ i j, ∃ u v : E → G, ContDiffAt ℝ ∞ u x₀ ∧ ContDiffAt ℝ ∞ v x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = (B x p i j).re ∧ (v x).val.1 p = (B x p i j).im) :
    ∃ F : E → G, ContDiffAt ℝ ∞ F x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, (A x p).PosDef ∧ (B x p).PosDef ∧
        (F x).val.1 p = Real.log ((B x p).det.re / (A x p).det.re) := by
  refine exists_shift_log_posDef A B (isCompact_range hA) (isCompact_range hB)
    (fun p => (hpos p).1) (fun p => (hpos p).2)
    (hherm.mono fun _ h p => (h p).1) (hherm.mono fun _ h p => (h p).2) ?_ ?_
  · intro i j
    obtain ⟨u,v,hu,hv,he⟩ := ha i j
    exact ⟨⟨u,hu,he.mono fun _ h p => (h p).1⟩,⟨v,hv,he.mono fun _ h p => (h p).2⟩⟩
  · intro i j
    obtain ⟨u,v,hu,hv,he⟩ := hb i j
    exact ⟨⟨u,hu,he.mono fun _ h p => (h p).1⟩,⟨v,hv,he.mono fun _ h p => (h p).2⟩⟩

end LeanGeometry.holderGraph
