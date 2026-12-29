module

public import ComplexSymbol
import Mathlib.Util.AssertNoSorry

/-!
# Public client of the chart heat equation

Use real and imaginary coordinates and check the normalization for the
identity Hermitian metric. Test the variable-coefficient existence theorem
with the estimate chosen before the source.
-/

namespace KAWA.ComplexSymbolClient
open KAWA Matrix Set Complex
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped ComplexOrder Matrix.Norms.Elementwise NNReal

assert_no_sorry KAWA.realCoordinates
assert_no_sorry KAWA.complexHeatMatrix
assert_no_sorry KAWA.complexHeatMatrix_posDef
assert_no_sorry KAWA.matrixLap_complexHeatMatrix
assert_no_sorry KAWA.complexHeatMatrix_holder
assert_no_sorry KAWA.exists_local_complex_heat_radius

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

noncomputable example : EuclideanSpace ℝ (Fin n ⊕ Fin n) ≃L[ℝ] V :=
  realCoordinates n

variable (L : EuclideanSpace ℝ ι ≃L[ℝ] (Fin n → ℂ))

noncomputable example : Mat → Matrix ι ι ℝ :=
  complexHeatMatrix L

example (A : Mat) (hA : A.PosDef) : (complexHeatMatrix L A).PosDef :=
  complexHeatMatrix_posDef L hA

example (A : Mat) (f : EU → ℝ) (x : EU) :
    matrixLap (complexHeatMatrix L A) (fderiv ℝ (fderiv ℝ f) x) =
      (A⁻¹ * leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ L.symm)) (L x))).trace.re :=
  matrixLap_complexHeatMatrix L A f x

example {P : Type*} [MetricSpace P] {A : P → Mat}
    {D β : ℝ≥0} (h : HolderWith D β (fun y ↦ (A y)⁻¹)) :
    ∃ C : ℝ≥0, ∀ i j, HolderWith C β (fun y ↦ complexHeatMatrix L (A y) i j) :=
  complexHeatMatrix_holder L h

example [Nonempty ι] {β R H : ℝ≥0} (y : EU)
    (G : ℝ → V → Mat) (hp : (G 0 (L y)).PosDef)
    (hb : 0 < β) (hb' : β < 1) (hR : 0 < R)
    (h : HolderWith H β ((parabolicCylinder (Icc (0 : ℝ) ((R : ℝ)^2))
      (Metric.closedBall y (R : ℝ))).domRestrict fun p ↦ (G p.time (L p.space))⁻¹)) :
    ∃ s : ℝ≥0, 0 < s ∧ s ≤ R ∧ ∃ M : ℝ≥0,
    ∀ (B : ℝ≥0) (F : ℝ → V → ℝ),
      (∀ p ∈ parabolicCylinder (Icc (0 : ℝ) ((s : ℝ)^2)) (Metric.closedBall y (s : ℝ)),
        ‖F p.time (L p.space)‖ ≤ B) →
      HolderWith B β ((parabolicCylinder (Icc (0 : ℝ) ((s : ℝ)^2))
        (Metric.closedBall y (s : ℝ))).domRestrict fun p ↦ F p.time (L p.space)) →
      ∃ u : ℝ → V → ℝ, u 0 = 0 ∧
        IsParabolicC2On (parabolicCylinder (Icc 0 ((s : ℝ)^2))
          (L '' Metric.closedBall y (s : ℝ))) u ∧
        (∀ t ∈ Icc 0 ((s : ℝ)^2), ∀ z ∈ L '' Metric.closedBall y (s : ℝ),
          HasDerivAt (fun q ↦ u q z)
            (((G t z)⁻¹ * leviMatrix (fderiv ℝ (fderiv ℝ (u t)) z)).trace.re + F t z) t) ∧
        eParabolicC2HolderGaugeOn β (parabolicCylinder (Icc 0 ((s : ℝ)^2))
          (Metric.closedBall y (s : ℝ))) (fun t ↦ u t ∘ L) ≤ ↑(M * B) :=
  exists_local_complex_heat_radius L y G hp hb hb' hR h

/-- In the ordered real and imaginary coordinates the scalar factor is
one quarter for the identity Hermitian metric in every dimension. -/
public theorem complexHeatMatrix_realCoordinates_one : complexHeatMatrix (realCoordinates n) 1 = (1 / 4 : ℝ) • (1 : Matrix
    (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  ext i j
  cases i <;> cases j <;>
    simp [complexHeatMatrix, realCoordinates, Matrix.trace, leviMatrix, leviValue,
      Matrix.one_apply, Pi.single_apply, apply_ite Complex.re, apply_ite Complex.im]
  all_goals rw [← Finset.sum_div]; simp [ite_div]

assert_no_sorry KAWA.ComplexSymbolClient.complexHeatMatrix_realCoordinates_one

-- Test a chart function directly, starting with its real Euclidean pullback.
example (G : Mat) (f : V → ℝ) (z : V) :
    matrixLap (complexHeatMatrix L G) (fderiv ℝ (fderiv ℝ (f ∘ L)) (L.symm z)) =
      (G⁻¹ * leviMatrix (fderiv ℝ (fderiv ℝ f) z)).trace.re := by
  have he : (f ∘ L) ∘ L.symm = f := by
    funext y
    simp
  rw [matrixLap_complexHeatMatrix, he, ContinuousLinearEquiv.apply_symm_apply]

end KAWA.ComplexSymbolClient
