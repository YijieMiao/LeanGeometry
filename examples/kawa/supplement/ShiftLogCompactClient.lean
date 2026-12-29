module

public import ShiftLogCompact
import Mathlib.Util.AssertNoSorry

/-!
# Tests with a compact metric cylinder and a moving numerator perturbation
-/

namespace LeanGeometry.holderGraph
open Filter
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {P : Type*} [MetricSpace P] [CompactSpace P] {n : ℕ} {α : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}
local notation "G" => (holderGraph (Prod.fst : P × P → P) Prod.snd
  (fun q : P × P => dist (Prod.fst q) (Prod.snd q) ^ α))
local notation "M" => Matrix (Fin n) (Fin n) ℂ

assert_no_sorry exists_shift_log_compact
#print axioms exists_shift_log_compact

example (ha : 0 < α) (A B : E → P → M)
    (hAp : ∀ p, (A x₀ p).PosDef) (hBp : ∀ p, (B x₀ p).PosDef)
    (hAh : ∀ᶠ x in 𝓝 x₀, ∀ p, (A x p).IsHermitian)
    (hBh : ∀ᶠ x in 𝓝 x₀, ∀ p, (B x p).IsHermitian)
    (hA : ∀ l : M →L[ℝ] ℝ, ∃ u : E → G, ContDiffAt ℝ ∞ u x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = l (A x p))
    (hB : ∀ l : M →L[ℝ] ℝ, ∃ u : E → G, ContDiffAt ℝ ∞ u x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = l (B x p)) :
    ∃ F : E → G, ContDiffAt ℝ ∞ F x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, (A x p).PosDef ∧ (B x p).PosDef ∧
        (F x).val.1 p = Real.log ((B x p).det.re / (A x p).det.re) :=
  exists_shift_log_compact ha A B hAp hBp hAh hBh hA hB

example (ha : 0 < α) (A H : E → P → M)
    (hAp : ∀ p, (A x₀ p).PosDef) (hBp : ∀ p, (A x₀ p + H x₀ p).PosDef)
    (hAh : ∀ᶠ x in 𝓝 x₀, ∀ p, (A x p).IsHermitian)
    (hHh : ∀ᶠ x in 𝓝 x₀, ∀ p, (H x p).IsHermitian)
    (hA : ∀ l : M →L[ℝ] ℝ, ∃ u : E → G, ContDiffAt ℝ ∞ u x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = l (A x p))
    (hH : ∀ l : M →L[ℝ] ℝ, ∃ u : E → G, ContDiffAt ℝ ∞ u x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = l (H x p)) :
    ∃ F : E → G, ContDiffAt ℝ ∞ F x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, (A x p).PosDef ∧ (A x p + H x p).PosDef ∧
        (F x).val.1 p = Real.log ((A x p + H x p).det.re / (A x p).det.re) := by
  refine exists_shift_log_compact ha A (fun x p => A x p + H x p) hAp hBp hAh ?_ hA ?_
  · filter_upwards [hAh,hHh] with x hx hy
    exact fun p => (hx p).add (hy p)
  · intro l
    obtain ⟨u,hu,eu⟩ := hA l
    obtain ⟨v,hv,ev⟩ := hH l
    refine ⟨fun x => u x + v x,hu.add hv,?_⟩
    filter_upwards [eu,ev] with x hx hy
    intro p
    change (u x).val.1 p + (v x).val.1 p = _
    rw [hx,hy,map_add]

end LeanGeometry.holderGraph
