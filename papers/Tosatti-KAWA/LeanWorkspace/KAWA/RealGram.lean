module

public import LeanWorkspace.KAWA.MetricDensity
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-!
# Matching the real and complex volume densities

An arbitrary real coordinate basis need not be unitary for the Hermitian
matrix. Its constant volume factor disappears after log differentiation.
-/

public section
namespace KAWA
open Matrix Complex Filter
open scoped Manifold ContDiff ComplexOrder Topology

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private noncomputable def firstPairing (v : V) : V →ₗ[ℝ] ℝ where
  toFun u := 2 * (star u ⬝ᵥ v).re
  map_add' x y := by rw [star_add, add_dotProduct, add_re, mul_add]
  map_smul' c x := by
    simp only [star_smul, star_trivial, smul_dotProduct, Complex.smul_re, smul_eq_mul,
      RingHom.id_apply]
    ring

private noncomputable def secondPairing (u : V) : V →ₗ[ℝ] ℝ where
  toFun v := 2 * (star u ⬝ᵥ v).re
  map_add' x y := by rw [dotProduct_add, add_re, mul_add]
  map_smul' c x := by
    simp only [dotProduct_smul, Complex.smul_re, smul_eq_mul, RingHom.id_apply]
    ring

variable (b : Module.Basis ι ℝ (Fin n → ℂ))

/-- Gram matrix of the real metric ω(·,i·) in an arbitrary real basis. -/
@[expose] noncomputable def realGram (A : Mat) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ 2 * (star (b i) ⬝ᵥ (A *ᵥ b j)).re

/-- Realification of the determinant includes the complex conjugate. -/
theorem realGram_det (A : Mat) :
    (realGram b A).det = (realGram b 1).det * Complex.normSq A.det := by
  have hm : realGram b A =
      realGram b 1 * LinearMap.toMatrix b b ((Matrix.toLin' A).restrictScalars ℝ) := by
    apply Matrix.ext
    intro i j
    have he := congrArg (secondPairing (b i)) (b.sum_repr (A *ᵥ b j))
    rw [map_sum] at he
    simp only [map_smul, smul_eq_mul] at he
    rw [Matrix.mul_apply]
    simp only [realGram, of_apply, one_mulVec, LinearMap.toMatrix_apply,
      LinearMap.restrictScalars_apply, Matrix.toLin'_apply]
    rw [← show (secondPairing (b i)) (A *ᵥ b j) = 2 * (star (b i) ⬝ᵥ (A *ᵥ b j)).re from rfl,
      ← he]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hm, det_mul, LinearMap.det_toMatrix, LinearMap.det_restrictScalars,
    LinearMap.det_toLin', Algebra.norm_complex_apply]

theorem realGram_posDef {A : Mat} (hA : A.PosDef) : (realGram b A).PosDef := by
  have hh : (realGram b A).IsHermitian := by
    ext i j
    have h := congrArg Complex.re (star_hermitian_pairing hA.isHermitian (b i) (b j))
    simp only [Complex.star_def, conj_re] at h
    simp only [conjTranspose_apply, realGram, of_apply, star_trivial, h]
  refine PosDef.of_dotProduct_mulVec_pos hh fun c hc ↦ ?_
  let u := ∑ i, c i • b i
  have hu : u ≠ 0 := by
    intro he
    apply hc
    funext i
    have ht := congrArg (b.coord i) he
    simpa [u, map_sum, b.coord_apply, Finsupp.single_apply] using ht
  have hp := (Complex.pos_iff.mp (hA.dotProduct_mulVec_pos hu)).1
  have hr (i : ι) : (realGram b A *ᵥ c) i = secondPairing (b i) (A *ᵥ u) := by
    change _ = secondPairing (b i) ((A.mulVecLin.restrictScalars ℝ) u)
    simp only [u, map_sum, map_smul, smul_eq_mul, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have he : star c ⬝ᵥ (realGram b A *ᵥ c) = firstPairing (A *ᵥ u) u := by
    rw [show firstPairing (A *ᵥ u) u = ∑ i, c i * firstPairing (A *ᵥ u) (b i) by
      change firstPairing (A *ᵥ u) (∑ i, c i • b i) = _
      simp only [map_sum, map_smul, smul_eq_mul]]
    simp only [dotProduct, Pi.star_apply, star_trivial, hr]
    rfl
  rw [he]
  exact mul_pos zero_lt_two hp

theorem realGram_density {A : Mat} (hA : A.PosDef) :
    Real.sqrt (realGram b A).det = Real.sqrt (realGram b 1).det * A.det.re := by
  have h := Complex.pos_iff.mp hA.det_pos
  rw [realGram_det, Complex.normSq_apply, ← h.2, mul_zero, add_zero, ← sq,
    Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq h.1.le]

theorem realGram_log_fderiv {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} (hw : IsKahler w) (e : Chart n X) {z : V}
    (hz : z ∈ e.val.target) :
    fderiv ℝ (fun y ↦ Real.log (Real.sqrt (realGram b (metricMatrix w e y)).det)) z =
    fderiv ℝ (fun y ↦ Real.log (metricMatrix w e y).det.re) z := by
  have he : (fun y ↦ Real.log (Real.sqrt (realGram b (metricMatrix w e y)).det)) =ᶠ[𝓝 z]
      fun y ↦ Real.log (Real.sqrt (realGram b 1).det) + Real.log (metricMatrix w e y).det.re := by
    filter_upwards [e.val.open_target.mem_nhds hz] with y hy
    rw [realGram_density b (metricMatrix_posDef hw e hy), Real.log_mul
      (Real.sqrt_pos.mpr (realGram_posDef b Matrix.PosDef.one).det_pos).ne'
      (metricMatrix_det_pos hw e hy).ne']
  rw [he.fderiv_eq, fderiv_const_add]

end KAWA
