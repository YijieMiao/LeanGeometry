module

public import LeanWorkspace.KAWA.LogDetComparison
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.Tactic.Ring

/-!
# Complex Hessians in charts

We use the matrix convention `star z ⬝ᵥ H *ᵥ z`. Thus the first matrix
index represents the antiholomorphic derivative. A real second derivative
is evaluated on both a direction and its rotation by multiplication by i.
-/

public section

namespace KAWA

open Matrix Set Filter Complex
open scoped Topology ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "V" => ι → ℂ
local notation "Bilin" => (V) →L[ℝ] (V) →L[ℝ] ℝ

/-- The sesquilinear part of a real second derivative in the convention
`∂²/(∂zⱼ ∂z̄ᵢ)`. -/
@[expose] noncomputable def leviValue (B : Bilin) (x y : V) : ℂ :=
  ⟨(B x y + B (I • x) (I • y)) / 4, (B (I • x) y - B x (I • y)) / 4⟩

/-- Entries of the Levi matrix in the standard coordinate basis. -/
@[expose] noncomputable def leviMatrix (B : Bilin) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ leviValue B (Pi.single i 1) (Pi.single j 1)

omit [Fintype ι] [DecidableEq ι] in
private theorem smul_coords (c : ℂ) (v : V) :
    c • v = c.re • v + c.im • (I • v) := by
  funext i
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
  rw [← mul_assoc, ← add_mul, Complex.re_add_im]

omit [Fintype ι] [DecidableEq ι] in
private theorem smul_coords_I (c : ℂ) (v : V) :
    I • (c • v) = c.re • (I • v) - c.im • v := by
  rw [smul_coords c, smul_add, smul_comm I c.re, smul_comm I c.im, smul_smul,
    I_mul_I, neg_one_smul, smul_neg, sub_eq_add_neg]

omit [Fintype ι] [DecidableEq ι] in
private theorem leviValue_smul_left (B : Bilin) (c : ℂ) (x y : V) :
    leviValue B (c • x) y = star c * leviValue B x y := by
  apply Complex.ext <;>
    simp only [leviValue, ↓smul_coords_I c, smul_coords c, map_add, map_sub, map_smul,
      _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul, Complex.star_def, mul_re, mul_im,
      conj_re, conj_im] <;> ring

omit [Fintype ι] [DecidableEq ι] in
private theorem leviValue_smul_right (B : Bilin) (c : ℂ) (x y : V) :
    leviValue B x (c • y) = c * leviValue B x y := by
  apply Complex.ext <;>
    simp only [leviValue, ↓smul_coords_I c, smul_coords c, map_add, map_sub, map_smul,
      smul_eq_mul, mul_re, mul_im] <;> ring

/-- The coordinate entries give the intended sesquilinear form in every direction. -/
theorem dotProduct_leviMatrix (B : Bilin) (x y : V) :
    star x ⬝ᵥ (leviMatrix B *ᵥ y) = leviValue B x y := by
  let L : (V) →ₛₗ[starRingEnd ℂ] (V) →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (leviValue B)
      (by
        intro u v w
        apply Complex.ext <;>
          simp only [leviValue, smul_add, map_add, _root_.add_apply,
            add_re, add_im] <;> ring)
      (leviValue_smul_left B)
      (by
        intro u v w
        apply Complex.ext <;> simp only [leviValue, smul_add, map_add, add_re, add_im] <;> ring)
      (leviValue_smul_right B)
  have hmat : LinearMap.toMatrix₂ (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι) L = leviMatrix B := by
    ext i j
    rw [LinearMap.toMatrix₂_apply, Pi.basisFun_apply, Pi.basisFun_apply]
    rfl
  have h := dotProduct_toMatrix₂_mulVec (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι) L x y
  rw [hmat, Pi.basisFun_equivFun] at h
  exact h

/-- Schwarz symmetry implies that the matrix of complex second derivatives
of a real-valued function is Hermitian. -/
theorem isHermitian_leviMatrix {f : (V) → ℝ} {a : V} (h : ContDiffAt ℝ 2 f a) :
    (leviMatrix (fderiv ℝ (fderiv ℝ f) a)).IsHermitian := by
  have hs := h.isSymmSndFDerivAt (by simp)
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  let B := fderiv ℝ (fderiv ℝ f) a
  let u : V := Pi.single i 1
  let v : V := Pi.single j 1
  change star (leviValue B v u) = leviValue B u v
  have sym : ∀ p q, B p q = B q p := hs
  apply Complex.ext
  · simp only [leviValue, Complex.star_def, conj_re]
    rw [sym v u, sym (I • v) (I • u)]
  · simp only [leviValue, Complex.star_def, conj_im]
    rw [sym (I • v) u, sym v (I • u)]
    ring

private theorem line_second_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {a : E} (hf : ContDiffAt ℝ 2 f a) (z : E) :
    ∃ D : ℝ → ℝ,
      (∀ᶠ r in 𝓝 0, HasDerivAt (fun s : ℝ ↦ f (a + s • z)) (D r) r) ∧
      HasDerivAt D (fderiv ℝ (fderiv ℝ f) a z z) 0 := by
  let p : ℝ → E := fun s ↦ a + s • z
  have hp : ∀ s, HasDerivAt p z s := fun s ↦ by
    simpa only [p, id_eq, one_smul] using ((hasDerivAt_id s).smul_const z).const_add a
  have hp₀ : p 0 = a := by simp [p]
  have ht : Tendsto p (𝓝 0) (𝓝 a) := hp₀ ▸ (hp 0).continuousAt.tendsto
  refine ⟨fun r ↦ fderiv ℝ f (p r) z, ?_, ?_⟩
  · filter_upwards [ht.eventually (hf.eventually (by simp))] with r hr
    exact (hr.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt r (hp r)
  · have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
    have hd' := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hp 0) hp₀.symm
    simpa only [Function.comp_apply, map_zero, add_zero] using
      hd'.clm_apply (hasDerivAt_const (0 : ℝ) z)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (ι → ℂ) X]

/-- The chart Hessian on its C² domain. Chart transitions need not be
holomorphic for this local expression in the fixed preferred chart. -/
@[expose] noncomputable def chartHessian (ι : Type*) [Fintype ι] [DecidableEq ι]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (ι → ℂ) X] (f : X → ℝ) (x : X)
    (_hf : ContDiffAt ℝ 2 (f ∘ (chartAt (ι → ℂ) x).symm) (chartAt (ι → ℂ) x x)) :
    Matrix ι ι ℂ :=
  leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ (chartAt (ι → ℂ) x).symm)) (chartAt (ι → ℂ) x x))

theorem chartHessian_isHermitian {f : X → ℝ} {x : X}
    (hf : ContDiffAt ℝ 2 (f ∘ (chartAt (ι → ℂ) x).symm) (chartAt (ι → ℂ) x x)) :
    (chartHessian ι f x hf).IsHermitian :=
  isHermitian_leviMatrix hf

/-- The sum of ordinary second derivatives along the real and imaginary
coordinate lines is four times the Levi quadratic form. -/
theorem chartHessian_directional {f : X → ℝ} {x : X}
    (hf : ContDiffAt ℝ 2 (f ∘ (chartAt (ι → ℂ) x).symm) (chartAt (ι → ℂ) x x)) (z : V) :
    let e := chartAt (ι → ℂ) x
    ∃ D : ℝ → ℝ, (∀ᶠ r in 𝓝 0, HasDerivAt (fun s : ℝ ↦
      f (e.symm (e x + s • z)) + f (e.symm (e x + s • (I • z)))) (D r) r) ∧
      HasDerivAt D (4 * (star z ⬝ᵥ (chartHessian ι f x hf *ᵥ z)).re) 0 := by
  obtain ⟨D, hd, hd'⟩ := line_second_deriv hf z
  obtain ⟨E, he, he'⟩ := line_second_deriv hf (I • z)
  refine ⟨D + E, ?_, ?_⟩
  · filter_upwards [hd, he] with r hr hr'
    exact hr.fun_add hr'
  · rw [chartHessian, dotProduct_leviMatrix]
    simp only [leviValue, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
    exact hd'.add he'

/-- Potential uniqueness for the chartwise parabolic complex Monge–Ampère
equation with background matrix `H` and density `Ω`. All spatial derivatives
are computed in the preferred chart. -/
theorem chart_log_det_unique [CompactSpace X] {T : ℝ} {φ ψ : X × ℝ → ℝ}
    {H : X × ℝ → Matrix ι ι ℂ} {Ω : X × ℝ → ℝ}
    (hφ : ContinuousOn φ (univ ×ˢ Ico 0 T)) (hψ : ContinuousOn ψ (univ ×ˢ Ico 0 T))
    (h₀ : ∀ x, φ (x, 0) = ψ (x, 0))
    (hΩ : ∀ t ∈ Ioo 0 T, ∀ x, 0 < Ω (x, t))
    (h₂φ : ∀ t ∈ Ioo 0 T, ∀ x : X, ContDiffAt ℝ 2
      ((fun y ↦ φ (y, t)) ∘ (chartAt (ι → ℂ) x).symm) (chartAt (ι → ℂ) x x))
    (h₂ψ : ∀ t ∈ Ioo 0 T, ∀ x : X, ContDiffAt ℝ 2
      ((fun y ↦ ψ (y, t)) ∘ (chartAt (ι → ℂ) x).symm) (chartAt (ι → ℂ) x x))
    (hA : ∀ t (ht : t ∈ Ioo 0 T), ∀ x,
      (H (x, t) + chartHessian ι (fun y ↦ φ (y, t)) x (h₂φ t ht x)).PosDef)
    (hB : ∀ t (ht : t ∈ Ioo 0 T), ∀ x,
      (H (x, t) + chartHessian ι (fun y ↦ ψ (y, t)) x (h₂ψ t ht x)).PosDef)
    (hdφ : ∀ t (ht : t ∈ Ioo 0 T), ∀ x, HasDerivWithinAt (fun s ↦ φ (x, s))
      (Real.log ((H (x, t) + chartHessian ι (fun y ↦ φ (y, t)) x (h₂φ t ht x)).det.re /
        Ω (x, t))) (Iio t) t)
    (hdψ : ∀ t (ht : t ∈ Ioo 0 T), ∀ x, HasDerivWithinAt (fun s ↦ ψ (x, s))
      (Real.log ((H (x, t) + chartHessian ι (fun y ↦ ψ (y, t)) x (h₂ψ t ht x)).det.re /
        Ω (x, t))) (Iio t) t)
    (x : X) {t : ℝ} (ht : t ∈ Ico 0 T) : φ (x, t) = ψ (x, t) := by
  let line : X → (ι → ℂ) → ℝ → X := fun y z r ↦
    (chartAt (ι → ℂ) y).symm (chartAt (ι → ℂ) y y + r • z)
  have hline : ∀ y z, line y z 0 = y := by
    intro y z
    simp only [line, zero_smul, add_zero]
    exact (chartAt (ι → ℂ) y).left_inv (mem_chart_source _ _)
  let M : (X × ℝ → ℝ) → X × ℝ → Matrix ι ι ℂ := fun f p ↦
    let e := chartAt (ι → ℂ) p.1
    H p + leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ f (y, p.2)) ∘ e.symm)) (e p.1))
  refine parabolic_log_det_unique (H := H) (A := M φ) (B := M ψ)
    hline hφ hψ h₀ hΩ hA hB hdφ hdψ ?_ ?_ x ht
  · intro u hu y z
    simp only [M, add_sub_cancel_left]
    exact chartHessian_directional (h₂φ u hu y) z
  · intro u hu y z
    simp only [M, add_sub_cancel_left]
    exact chartHessian_directional (h₂ψ u hu y) z

end KAWA
