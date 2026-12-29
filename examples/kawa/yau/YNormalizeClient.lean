module

import YNormalize
import YCurve
import Mathlib.Util.AssertNoSorry

/-! Change of normalization and Tosatti (1.1) on every compact connected Kähler curve. -/

open KAWA KAWA.Yau MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

assert_no_sorry KAWA.Yau.prescribed_iff_normalized

section General
variable {n : ℕ} [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

example {p : ↥(closedForms n X)} (hp : IsKahler p) :
    (∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x) ↔
    (∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (F : FunR),
      (∫ x, (Real.exp (F x) - 1) ∂μ(hb)) = 0 →
      ∃! u : FunR, sSup (Set.range ⇑u) = 0 ∧ IsKahler (b + ddC n X u) ∧
        ∀ x, relativeDet hb (b + ddC n X u) x = Real.exp (F x)) :=
  prescribed_iff_normalized hp
end General

section Curve
variable [ChartedSpace (Fin 1 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω X]
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin 1 → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel 1) X (realMetric h)

example (b : ↥(closedForms 1 X)) (hb : IsKahler b) (F : FunR)
    (hF : (∫ x, (Real.exp (F x) - 1) ∂μ(hb)) = 0) :
    ∃! u : FunR, sSup (Set.range ⇑u) = 0 ∧ IsKahler (b + ddC 1 X u) ∧
      ∀ x, relativeDet hb (b + ddC 1 X u) x = Real.exp (F x) :=
  (prescribed_iff_normalized hb).mp (curve_prescribed hb) b hb F hF
end Curve
