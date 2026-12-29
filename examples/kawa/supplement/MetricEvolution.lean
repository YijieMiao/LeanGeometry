module

public import LeanGeometry.KahlerRicciFlow.FlowEvolution
public import LeanGeometry.Geometry.Kahler.TraceContraction
public import ComplexSymbol
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Ring

/-!
# Metric evolution in a real coordinate ball

For the local estimates in Tosatti, KAWA, Theorem 3.11, p. 23,
the principal operator acts by the same real positive definite matrix
on all entries of the metric. The remaining term is a quadratic
expression in the first spatial derivatives. The chart identities
retain the derivative from the right at the initial time.
-/

public section
noncomputable section
namespace KAWA
open Matrix Complex Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder Topology
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder

set_option maxHeartbeats 1000000

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "b(" i ")" => (Pi.single (i : Fin n) (1 : ℂ))

section Mixed
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [SMulCommClass ℝ ℂ F]

omit [SMulCommClass ℝ ℂ F] in
private theorem test_smul (l : F →L[ℝ] ℝ) (a : ℂ) (x : F) :
    l (a • x) = a.re * l x + a.im * l (I • x) := by
  have he : a • x = a.re • x + a.im • (I • x) := by
    rw [← smul_one_smul ℂ a.re, ← smul_one_smul ℂ a.im, Complex.real_smul, Complex.real_smul,
        mul_one, mul_one, smul_smul, ← add_smul, Complex.re_add_im]
  rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

omit [SMulCommClass ℝ ℂ F] in
private theorem test_mixed (l : F →L[ℝ] ℝ) (a : ℂ) (A B C D : F) :
    l (a • ((2 : ℂ)⁻¹ • ((2 : ℂ)⁻¹ • (A - I • B) +
      I • ((2 : ℂ)⁻¹ • (C - I • D))))) =
    (a * (⟨(l A + l D) / 4, (l C - l B) / 4⟩ : ℂ)).re +
    (a * (⟨(l (I • A) + l (I • D)) / 4, (l (I • C) - l (I • B)) / 4⟩ : ℂ)).im := by
  simp only [smul_sub, smul_add, smul_smul, map_add, map_sub, test_smul l (_ * _)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.re_ofNat, Complex.im_ofNat]
  ring

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [SMulCommClass ℝ ℂ F] in
private theorem hess_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : F →L[ℝ] ℝ) {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (fderiv ℝ (l ∘ f)) x u v = l (fderiv ℝ (fderiv ℝ f) x u v) := by
  have he := congrArg (fun B : E [×2]→L[ℝ] ℝ ↦ B ![u,v])
    (l.iteratedFDeriv_comp_left (i := 2) hf le_rfl)
  simpa [iteratedFDeriv_two_apply] using he

private theorem test_trace (l : F →L[ℝ] ℝ) {A : Mat} (hA : A.PosDef)
    {g : V → F} {z : V} (hg : ContDiffAt ℝ 2 g z) :
    l (∑ k, ∑ j, A⁻¹ k j •
      wirtingerBar (fun y ↦ wirtinger g y b(k)) z b(j)) =
    (A⁻¹ * leviMatrix (fderiv ℝ (fderiv ℝ (l ∘ g)) z)).trace.re := by
  let m : F →L[ℝ] ℝ := l.comp (I • ContinuousLinearMap.id ℝ F)
  let B := leviMatrix (fderiv ℝ (fderiv ℝ (m ∘ g)) z)
  have hr : B.IsHermitian := isHermitian_leviMatrix (m.contDiff.contDiffAt.comp z hg)
  have hs : star (A⁻¹ * B).trace = (A⁻¹ * B).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hr.eq, hA.inv.isHermitian.eq, trace_mul_comm]
  have hi : (A⁻¹ * B).trace.im = 0 := by
    have he := congrArg Complex.im hs
    rw [Complex.star_def, Complex.conj_im] at he
    linarith
  conv_rhs => rw [← add_zero (A⁻¹ * leviMatrix (fderiv ℝ (fderiv ℝ (l ∘ g)) z)).trace.re, ← hi]
  simp only [map_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
    Complex.im_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [wirtingerBar, fderiv_wirtinger_apply hg, fderiv_wirtinger_apply hg, test_mixed]
  simp only [B, leviMatrix, Matrix.of_apply, leviValue, hess_test _ hg]
  rfl

/-- Matrix-valued and more generally complex normed space-valued version of
the Levi contraction. The same principal operator acts on every component. -/
theorem matrixLap_complexHeatMatrix_vector (L : EU ≃L[ℝ] V) {A : Mat} (hA : A.PosDef)
    {g : V → F} {x : EU} (hg : ContDiffAt ℝ 2 g (L x)) :
    matrixLap (complexHeatMatrix L A) (fderiv ℝ (fderiv ℝ (g ∘ L)) x) =
    ∑ k, ∑ j, A⁻¹ k j • wirtingerBar (fun y ↦ wirtinger g y b(k)) (L x) b(j) := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hnorm (v : F) : ∃ l : F →L[ℝ] ℝ, l v = ‖v‖ := by
    obtain ⟨l,_,hl⟩ := exists_dual_vector'' ℝ v
    exact ⟨l,hl⟩
  obtain ⟨l,hl⟩ := hnorm
    (matrixLap (complexHeatMatrix L A) (fderiv ℝ (fderiv ℝ (g ∘ L)) x) -
      ∑ k, ∑ j, A⁻¹ k j • wirtingerBar (fun y ↦ wirtinger g y b(k)) (L x) b(j))
  rw [← hl, map_sub, test_trace l hA hg, sub_eq_zero]
  have hv : ContDiffAt ℝ 2 (g ∘ L) x := hg.comp x L.contDiff.contDiffAt
  have he : (l ∘ (g ∘ L)) ∘ L.symm = l ∘ g := by ext y; simp
  have ht := matrixLap_complexHeatMatrix L A (l ∘ (g ∘ L)) x
  rw [he] at ht
  rw [← ht]
  simp only [matrixLap, map_sum, map_smul, hess_test l hv]

end Mixed

/-- The lower-order part of the component system at a fixed point.
Both occurrences of the inverse are evaluated at the same matrix. -/
@[expose] def metricHeatSource (G : Mat) (D : V →L[ℝ] Mat) : Mat :=
  - ∑ k, ∑ l, G⁻¹ k l •
    (((2 : ℂ)⁻¹ • (D b(l) + I • D (I • b(l)))) *
      (G⁻¹ * ((2 : ℂ)⁻¹ • (D b(k) - I • D (I • b(k))))))

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ}

/-- Mixed Wirtinger form of the metric equation in a holomorphic chart. -/
theorem IsKahlerRicciFlow.hasDerivWithinAt_metricMatrix_mixed
    (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ico 0 T)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let g := metricMatrix (w t) e
    HasDerivWithinAt (fun s ↦ metricMatrix (w s) e z)
      ((∑ k, ∑ l, (g z)⁻¹ k l •
        wirtingerBar (fun y ↦ wirtinger g y b(k)) z b(l)) +
        metricHeatSource (g z) (fderiv ℝ g z)) (Ico 0 T) t := by
  intro g
  have hp := hw.2.2.choose t ht
  have h := hw.hasDerivWithinAt_metricMatrix ht hp e hz
  rw [← ricciForm_matrix_contracted hp e hz] at h
  simp only [loweredCurvature_product hp e hz, smul_add, smul_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, neg_add, neg_neg] at h
  exact h

/-- Real-coordinate metric system, including the derivative at zero.
The source uses the chart differential before the constant linear change
of variables. The matrix `complexHeatMatrix` is positive definite. -/
theorem IsKahlerRicciFlow.hasDerivWithinAt_metricMatrix_heat
    (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ico 0 T)
    (e : Chart n X) (L : EU ≃L[ℝ] V) {x : EU} (hz : L x ∈ e.val.target) :
    let g := metricMatrix (w t) e
    HasDerivWithinAt (fun s ↦ metricMatrix (w s) e (L x))
      (matrixLap (complexHeatMatrix L (g (L x))) (fderiv ℝ (fderiv ℝ (g ∘ L)) x) +
        metricHeatSource (g (L x)) (fderiv ℝ g (L x))) (Ico 0 T) t := by
  intro g
  have hp := hw.2.2.choose t ht
  have hg : ContDiffAt ℝ 2 g (L x) := (metricMatrix_smooth (w t) e hz).of_le (by simp)
  have hA : (g (L x)).PosDef := metricMatrix_posDef hp e hz
  erw [matrixLap_complexHeatMatrix_vector L hA hg]
  exact hw.hasDerivWithinAt_metricMatrix_mixed ht e hz

end KAWA
