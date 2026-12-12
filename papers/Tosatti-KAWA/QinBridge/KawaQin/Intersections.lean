module

public import KawaQin.NefRigidity
public import KawaQin.WedgeSymmetry
public import KawaQin.WedgeExpansion
import KawaQin.Coefficient
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Higher mixed intersections in the proof of Proposition 6.4

The slots in S receive a, those outside S receive ω. All factors are real
(1,1)-forms. In the interleaved holomorphic volume basis the real volume
element has coordinate density det G, while ωⁿ has density n! det G.
-/

public section
namespace KAWA
open Matrix MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- Coefficient of the wedge product divided by the reference determinant. -/
@[expose] noncomputable def mixedDetRatio (A G : Mat) (S : Finset (Fin n)) : ℝ :=
  (topWedgeCoeff (fun i ↦ if i ∈ S then Aᵀ else Gᵀ)).re / G.det.re

private noncomputable def wedgePoly (A G : Mat) : Polynomial ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
    Polynomial.C (mixedDetRatio A G S) * Polynomial.X ^ S.card

private theorem wedgePoly_eval (A G : Mat) (t : ℝ) :
    (wedgePoly A G).eval t = (n.factorial : ℝ) * ((G + t • A).det.re / G.det.re) := by
  have he := congrArg Complex.re (topWedgeCoeff_add_smul A G t)
  rw [topWedgeCoeff_self, det_transpose] at he
  simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at he
  rw [← mul_div_assoc, he, Finset.sum_div]
  simp only [wedgePoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, mixedDetRatio, div_mul_eq_mul_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]

private theorem wedgePoly_degree (A G : Mat) : (wedgePoly A G).degree < ↑(n+1) := by
  apply (Polynomial.degree_lt_iff_coeff_zero _ (n+1)).mpr
  intro m hm
  rw [wedgePoly, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  have hl : S.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
  rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (show m ≠ S.card by omega)]

private theorem wedgePoly_coeff (A G : Mat) (S : Finset (Fin n)) :
    (wedgePoly A G).coeff S.card =
      (n.choose S.card : ℝ) * mixedDetRatio A G S := by
  rw [wedgePoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, eq_comm (a := S.card), ← Finset.sum_filter,
    ← Finset.powersetCard_eq_filter]
  have he := congrArg Complex.re (sum_powersetCard_topWedgeCoeff Aᵀ Gᵀ S.card S rfl)
  simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] at he
  unfold mixedDetRatio
  rw [← Finset.sum_div, he, mul_div_assoc]

attribute [local instance] realEuclideanModel_manifold
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w a b : ↥(closedForms n X)}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)
local notation "V" => Fin n → ℂ

/-- The ratio in an arbitrary chart agrees with the coefficient obtained
by interpolating the signed densities. In particular the coordinate formula
is independent of the chart, also when a is degenerate. -/
theorem mixedDetRatio_interpolation (hw : IsKahler w) (a : ↥(closedForms n X))
    (S : Finset (Fin n)) (e : Chart n X) {x : X} (hx : x ∈ e.val.source) :
    mixedDetRatio (metricMatrix a e (e.val x)) (metricMatrix w e (e.val x)) S =
      (∑ i ∈ Finset.range (n+1), (n.factorial : ℝ) *
        relativeDet hw (w + (i : ℝ) • a) x *
        (Lagrange.basis (Finset.range (n+1)) (fun j : ℕ ↦ (j : ℝ)) i).coeff S.card) /
          (n.choose S.card : ℝ) := by
  let A := metricMatrix a e (e.val x)
  let G := metricMatrix w e (e.val x)
  let p := wedgePoly A G
  have hinj : Set.InjOn (fun j : ℕ ↦ (j : ℝ)) ↑(Finset.range (n+1)) := Nat.cast_injective.injOn
  have h := congrArg (fun q : Polynomial ℝ ↦ q.coeff S.card)
    (Lagrange.eq_interpolate hinj (f := p) (by rw [Finset.card_range]; exact wedgePoly_degree _ _))
  have he (t : ℝ) : p.eval t = (n.factorial : ℝ) * relativeDet hw (w + t • a) x := by
    rw [relativeDet_chart hw _ e hx, metricMatrix_add, metricMatrix_smul]
    exact wedgePoly_eval A G t
  simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, he] at h
  have hle : S.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
  rw [← h, show p = wedgePoly A G from rfl, wedgePoly_coeff, mul_div_cancel_left₀ _
    (Nat.cast_pos.mpr (Nat.choose_pos hle) : 0 < (n.choose S.card : ℝ)).ne']

theorem continuous_mixedDetRatio (hw : IsKahler w) (a : ↥(closedForms n X)) (S : Finset (Fin n)) :
    Continuous (fun x : X ↦ mixedDetRatio (metricMatrix a (achart V x) (chartAt V x x))
      (metricMatrix w (achart V x) (chartAt V x x)) S) := by
  have he (x : X) := mixedDetRatio_interpolation hw a S (achart V x)
    (show x ∈ (achart V x).val.source from mem_chart_source _ _)
  apply Continuous.congr _ (fun x ↦ (he x).symm)
  exact (continuous_finsetSum _ fun _ _ ↦
    (continuous_const.mul (continuous_relativeDet hw _)).mul continuous_const).div_const _

/-- Integral of the mixed wedge product. The choice of the slots has no effect. -/
@[expose] noncomputable def mixedPowerIntegral (hw : IsKahler w)
    (a : ↥(closedForms n X)) (S : Finset (Fin n)) : ℝ :=
  ∫ x, mixedDetRatio (metricMatrix a (achart V x) (chartAt V x x))
    (metricMatrix w (achart V x) (chartAt V x x)) S ∂μ(hw)

theorem mixedPowerIntegral_card (hw : IsKahler w) (a : ↥(closedForms n X))
    {S T : Finset (Fin n)} (h : S.card = T.card) :
    mixedPowerIntegral hw a S = mixedPowerIntegral hw a T := by
  unfold mixedPowerIntegral
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    simp only [mixedDetRatio, topWedgeCoeff_eq_of_card_eq _ _ _ _ h])

theorem mixedPowerIntegral_zero_of_class_zero (hw : IsKahler w)
    (ha : classOf n X a = 0) (S : Finset (Fin n)) (hS : S.Nonempty) :
    mixedPowerIntegral hw a S = 0 := by
  let : IsFiniteMeasure μ(hw) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let A := fun x ↦ metricMatrix a (achart V x) (chartAt V x x)
  let G := fun x ↦ metricMatrix w (achart V x) (chartAt V x x)
  let P := fun x ↦ wedgePoly (A x) (G x)
  have he (t : ℝ) (x : X) : (P x).eval t = (n.factorial : ℝ) * relativeDet hw (w + t • a) x := by
    simp only [P, wedgePoly_eval, relativeDet, metricMatrix_add, metricMatrix_smul, A, G]
  have hi (t : ℝ) : Integrable (fun x ↦ (P x).eval t) μ(hw) := by
    simp_rw [he]
    exact ((continuous_relativeDet hw _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  have hc (t : ℝ) : (∫ x, (P x).eval t ∂μ(hw)) = topPowerIntegral hw w := by
    simp_rw [he, integral_const_mul]
    apply topPowerIntegral_eq_of_class_eq
    rw [map_add, map_smul, ha, smul_zero, add_zero]
  have hz := integral_coeff_eq_zero_of_constant
    (fun x ↦ wedgePoly_degree (A x) (G x)) hi hc (Finset.card_pos.mpr hS).ne'
  simp only [wedgePoly_coeff, integral_const_mul] at hz
  have hle : S.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
  exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_pos.mpr (Nat.choose_pos hle) : 0 < (_ : ℝ)).ne'

/-- The first mixed intersection of a nef class controls every higher mixed
intersection. Taking two slots gives the second vanishing on p. 79. -/
theorem nef_mixed_vanishing (hn : 0 < n) (hw : IsKahler w)
    (ha : IsNef n X (classOf n X a)) (hz : firstMixedIntegral hn hw a = 0) :
    (∀ S : Finset (Fin n), S.Nonempty → mixedPowerIntegral hw a S = 0) ∧
      classOf n X a = 0 := by
  have h := (firstMixed_eq_zero_iff_of_nef hn hw ha).mp hz
  exact ⟨mixedPowerIntegral_zero_of_class_zero hw h, h⟩

end KAWA
