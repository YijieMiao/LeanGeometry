module

import KAWAYau

import Mathlib.Util.AssertNoSorry

/-! Literal smooth solver, its uniqueness, and the sharp ratio without a solver hypothesis. -/

open KAWA KAWA.Mass KAWA.Yau
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms 1 X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin 1 → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

assert_no_sorry KAWA.Yau.curve_relativeDet
assert_no_sorry KAWA.Yau.curve_kahler_of_trace
assert_no_sorry KAWA.Yau.curve_prescribed
assert_no_sorry KAWA.Yau.curve_ratio_realization

example (hp : IsKahler p) (a : ↥(closedForms 1 X)) (x : X) :
    relativeDet hp a x = metricTrace hp a x := curve_relativeDet hp a x

example (hp : IsKahler p) (a : ↥(closedForms 1 X))
    (ha : ∀ x, 0 < metricTrace hp a x) : IsKahler a := curve_kahler_of_trace hp a ha

variable [ConnectedSpace X]

example (hp : IsKahler p) :
    ∀ b : ↥(closedForms 1 X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms 1 X)) (k : ℝ),
        IsKahler q ∧ classOf 1 X q = classOf 1 X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x :=
  curve_prescribed hp

example (hp : IsKahler p) (b : ↥(closedForms 1 X)) (hb : IsKahler b)
    (ρ : FunR) (hρ : ∀ x, 0 < ρ x) :
    ∃! z : ↥(closedForms 1 X) × ℝ, IsKahler z.1 ∧ classOf 1 X z.1 = classOf 1 X b ∧
      0 < z.2 ∧ ∀ x, relativeDet hp z.1 x = z.2 * ρ x := by
  obtain ⟨q,k,hq,hc,hk,he⟩ := curve_prescribed hp b hb ρ hρ
  refine ⟨(q,k), ⟨hq,hc,hk,he⟩, ?_⟩
  rintro ⟨r,l⟩ ⟨hr,hd,_,hf⟩
  obtain ⟨h₁,h₂⟩ := prescribed_unique hp hρ hr hq hd hc hf he
  exact Prod.ext h₁ h₂

example (hp : IsKahler p) (ha : IsNef 1 X (classOf 1 X α)) (hv : 0 < topPowerIntegral hp α) :
    let m := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin 1))
    let t := topPowerIntegral hp α / ((1 : ℝ) * m)
    0 < m ∧ 0 < t ∧ HasLocalRealization hp α t :=
  curve_ratio_realization hp ha hv

example (hp : IsKahler p) (ha : IsNef 1 X (classOf 1 X α)) (hv : 0 < topPowerIntegral hp α) :
    ∃ t : ℝ, 0 < t ∧ HasLocalRealization hp α t := by
  obtain ⟨_, ht, hT⟩ := ratio_realization hp ha hv (curve_prescribed hp)
  exact ⟨_, ht, hT⟩
