module

public import LeanGeometry.KahlerRicciFlow.ParabolicSymbol
public import LocalHeat
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-!
# The complex Laplacian in real Euclidean coordinates

For KAWA (3.9), choose a real linear coordinate equivalence to the chart.
Pull the Levi contraction through that equivalence, including its factor
of one quarter. The resulting matrix acts by Qin's `matrixLap`.
-/

public section
noncomputable section
namespace KAWA

open Matrix Complex Set
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped ComplexOrder Matrix.Norms.Elementwise NNReal ContDiff

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "Bi" => (V →L[ℝ] Cov)

/-- Ordered real and imaginary coordinates of a complex chart. -/
@[expose] def realCoordinates (n : ℕ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) ≃L[ℝ] (Fin n → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x i ↦ ⟨x (.inl i), x (.inr i)⟩
      invFun := fun z ↦ WithLp.toLp 2 (Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im))
      map_add' := by intro x y; rfl
      map_smul' := by
        intro r x
        funext i
        apply Complex.ext <;> simp
      left_inv := by
        intro x
        ext i
        cases i <;> rfl
      right_inv := by intro z; rfl }

variable (L : EuclideanSpace ℝ ι ≃L[ℝ] (Fin n → ℂ))

private def realDual (i : ι) : Cov := (EuclideanSpace.proj i).comp L.symm.toContinuousLinearMap

private def complexContract (A : Mat) : Bi →ₗ[ℝ] ℝ where
  toFun B := (A⁻¹ * leviMatrix B).trace.re
  map_add' B C := by
    have he : leviMatrix (B + C) = leviMatrix B + leviMatrix C := by
      ext i j
      apply Complex.ext <;> simp [leviMatrix, leviValue] <;> ring
    rw [he, Matrix.mul_add, trace_add, Complex.add_re]
  map_smul' r B := by
    have he : leviMatrix (r • B) = r • leviMatrix B := by
      ext i j
      apply Complex.ext <;> simp [leviMatrix, leviValue] <;> ring
    rw [he, Matrix.mul_smul, trace_smul, Complex.smul_re]
    rfl

/-- The real coefficient matrix of the Levi contraction in coordinates `L`.
The factor of one quarter is in `leviMatrix`, also for mixed directions. -/
@[expose] def complexHeatMatrix (A : Mat) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    (A⁻¹ * leviMatrix (((EuclideanSpace.proj i).comp L.symm.toContinuousLinearMap).smulRight
      ((EuclideanSpace.proj j).comp L.symm.toContinuousLinearMap))).trace.re

omit [DecidableEq ι] in
private theorem symm_contraction {A : Mat} (hA : A.PosDef) (D E : Cov) :
    complexContract A (D.smulRight E) = complexContract A (E.smulRight D) := by
  have he : leviMatrix (D.smulRight E) = (leviMatrix (E.smulRight D))ᴴ := by
    ext i j
    apply Complex.ext <;> simp [leviMatrix, leviValue] <;> ring
  change (A⁻¹ * leviMatrix (D.smulRight E)).trace.re = (A⁻¹ * leviMatrix (E.smulRight D)).trace.re
  rw [he, trace_mul_comm, ← hA.inv.isHermitian.eq, ← conjTranspose_mul, trace_conjTranspose,
    Complex.star_def, conj_re, hA.inv.isHermitian.eq]

omit [DecidableEq ι] in
private theorem realDual_sum (x : V) :
    ∑ i, (realDual L i x) • L (EuclideanSpace.basisFun ι ℝ i) = x := by
  simp only [← map_smul, ← map_sum]
  have h := (EuclideanSpace.basisFun ι ℝ).sum_repr (L.symm x)
  simpa using! congrArg L h

omit [DecidableEq ι] in
private theorem decompose (B : Bi) :
    B = ∑ i, ∑ j, B (L (EuclideanSpace.basisFun ι ℝ i)) (L (EuclideanSpace.basisFun ι ℝ j)) •
      (realDual L i).smulRight (realDual L j) := by
  ext x y
  conv_lhs =>
    arg 1
    arg 2
    rw [← realDual_sum L x]
  conv_lhs => arg 2; rw [← realDual_sum L y]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

omit [DecidableEq ι] in
private theorem complexContract_eq_sum (A : Mat) (B : Bi) :
    (A⁻¹ * leviMatrix B).trace.re =
      ∑ i, ∑ j, complexHeatMatrix L A i j *
        B (L (EuclideanSpace.basisFun ι ℝ i)) (L (EuclideanSpace.basisFun ι ℝ j)) := by
  change complexContract A B = _
  conv_lhs => rw [decompose L B]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]
  rfl

private theorem realDual_sum_apply (v : ι → ℝ) (i : ι) :
    (∑ j, v j • realDual L j) (L (EuclideanSpace.basisFun ι ℝ i)) = v i := by
  simp [realDual, EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- The real principal matrix is symmetric and positive definite. Its
quadratic form on `v` is the complex principal symbol on the corresponding
real covector. -/
theorem complexHeatMatrix_posDef {A : Mat} (hA : A.PosDef) :
    (complexHeatMatrix L A).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.ext
    intro i j
    rw [conjTranspose_apply, star_trivial]
    exact symm_contraction hA (realDual L j) (realDual L i)
  intro v hv
  let D := ∑ j, v j • realDual L j
  have hn : D ≠ 0 := by
    intro hd
    apply hv
    funext i
    rw [← realDual_sum_apply L v i, show (∑ j, v j • realDual L j) = 0 from hd]
    rfl
  have hp := (Complex.pos_iff.mp (complexLaplacian_symbol_pos hA hn)).1
  rw [complexContract_eq_sum L] at hp
  rw [star_trivial]
  simp only [D, ContinuousLinearMap.smulRight_apply, realDual_sum_apply, _root_.smul_apply, smul_eq_mul] at hp
  refine hp.trans_eq ?_
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

omit [DecidableEq ι] in
private theorem hessian_real_comp (u : EU → ℝ) (x v w : EU) :
    fderiv ℝ (fderiv ℝ (u ∘ L.symm)) (L x) (L v) (L w) =
      fderiv ℝ (fderiv ℝ u) x v w := by
  have h := L.symm.iteratedFDerivWithin_comp_right u uniqueDiffOn_univ (mem_univ (L.symm (L x))) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ] at h
  have hh := congrArg (fun B ↦ B ![L v, L w]) h
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] using hh

omit [DecidableEq ι] in
/-- Qin's real matrix Laplacian on the Euclidean function is exactly the
complex trace Laplacian on its expression in the holomorphic chart. -/
theorem matrixLap_complexHeatMatrix (A : Mat) (u : EU → ℝ) (x : EU) :
    matrixLap (complexHeatMatrix L A) (fderiv ℝ (fderiv ℝ u) x) =
      (A⁻¹ * leviMatrix (fderiv ℝ (fderiv ℝ (u ∘ L.symm)) (L x))).trace.re := by
  rw [complexContract_eq_sum L]
  simp only [matrixLap, smul_eq_mul, hessian_real_comp]

private def coefficientFunctional (D E : Cov) : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ (H * leviMatrix (D.smulRight E)).trace.re
      map_add' := by
        intro H K
        rw [Matrix.add_mul, trace_add, Complex.add_re]
      map_smul' := by
        intro r H
        rw [Matrix.smul_mul, trace_smul, Complex.smul_re]
        rfl }

omit [DecidableEq ι] in
/-- Hölder control of the inverse Hermitian matrices gives a single
Hölder constant for all the real principal coefficients. -/
theorem complexHeatMatrix_holder {P : Type*} [MetricSpace P] {A : P → Mat}
    {D α : ℝ≥0} (h : HolderWith D α (fun p ↦ (A p)⁻¹)) :
    ∃ C : ℝ≥0, ∀ i j, HolderWith C α (fun p ↦ complexHeatMatrix L (A p) i j) := by
  let T := fun i j ↦ coefficientFunctional (realDual L i) (realDual L j)
  have hex (p : ι × ι) : ∃ c : ℝ≥0, HolderWith c α ((T p.1 p.2) ∘ fun y ↦ (A y)⁻¹) := by
    have he := (T p.1 p.2).lipschitzWith.holderWith.comp h
    rw [one_mul] at he
    exact ⟨_,he⟩
  choose C hC using hex
  refine ⟨Finset.univ.sup C,?_⟩
  intro i j
  have hl : C (i,j) ≤ Finset.univ.sup C := Finset.le_sup (f := C) (Finset.mem_univ _)
  exact holderOnWith_univ.mp (((hC (i,j)).holderOnWith univ).mono_const hl)

/-- A local zero-initial solution for the complex trace Laplacian.
The coefficient data are the Hermitian metric and Hölder control of its
inverse. The radius and estimate precede the real forcing. Both the equation
and the regularity hold up to the two time faces. The Hölder gauge is taken
in the chosen real coordinates and no lateral boundary values are imposed. -/
theorem exists_local_complex_heat_radius [Nonempty ι] {α r D : ℝ≥0}
    (x₀ : EU) (A : ℝ → V → Mat) (hA : (A 0 (L x₀)).PosDef)
    (ha : 0 < α) (ha' : α < 1) (hr : 0 < r)
    (hcoef : HolderWith D α ((parabolicCylinder (Icc (0 : ℝ) ((r : ℝ)^2))
      (Metric.closedBall x₀ (r : ℝ))).domRestrict fun p ↦ (A p.time (L p.space))⁻¹)) :
    ∃ s : ℝ≥0, 0 < s ∧ s ≤ r ∧ ∃ M : ℝ≥0,
    ∀ (C : ℝ≥0) (g : ℝ → V → ℝ),
      (∀ p ∈ parabolicCylinder (Icc (0 : ℝ) ((s : ℝ)^2)) (Metric.closedBall x₀ (s : ℝ)),
        ‖g p.time (L p.space)‖ ≤ C) →
      HolderWith C α ((parabolicCylinder (Icc (0 : ℝ) ((s : ℝ)^2))
        (Metric.closedBall x₀ (s : ℝ))).domRestrict fun p ↦ g p.time (L p.space)) →
      ∃ u : ℝ → V → ℝ, u 0 = 0 ∧
        IsParabolicC2On (parabolicCylinder (Icc 0 ((s : ℝ)^2))
          (L '' Metric.closedBall x₀ (s : ℝ))) u ∧
        (∀ t ∈ Icc 0 ((s : ℝ)^2), ∀ z ∈ L '' Metric.closedBall x₀ (s : ℝ),
          HasDerivAt (fun q ↦ u q z)
            (((A t z)⁻¹ * leviMatrix (fderiv ℝ (fderiv ℝ (u t)) z)).trace.re + g t z) t) ∧
        eParabolicC2HolderGaugeOn α (parabolicCylinder (Icc 0 ((s : ℝ)^2))
          (Metric.closedBall x₀ (s : ℝ))) (fun t ↦ u t ∘ L) ≤ ↑(M * C) := by
  let P := parabolicCylinder (Icc (0 : ℝ) ((r : ℝ)^2)) (Metric.closedBall x₀ (r : ℝ))
  obtain ⟨B,hB⟩ := complexHeatMatrix_holder L
    (A := fun p : P ↦ A p.val.time (L p.val.space)) hcoef
  obtain ⟨s,hs,hsr,M,H⟩ := LocalHeat.exists_local_heat_radius (F := ℝ) x₀
    (fun t x ↦ complexHeatMatrix L (A t (L x))) (complexHeatMatrix_posDef L hA)
    ha ha' hr hB
  refine ⟨s,hs,hsr,M,?_⟩
  intro C g hm hg
  obtain ⟨v,hv0,hv,he,hbound⟩ := H C (fun t ↦ g t ∘ L) hm hg
  let u := fun t ↦ v t ∘ L.symm
  have hd (t : ℝ) (ht : t ∈ Icc 0 ((s : ℝ)^2)) (z : V)
      (hz : z ∈ L '' Metric.closedBall x₀ (s : ℝ)) :
      HasDerivAt (fun q ↦ u q z)
        (((A t z)⁻¹ * leviMatrix (fderiv ℝ (fderiv ℝ (u t)) z)).trace.re + g t z) t := by
    obtain ⟨x,hx,rfl⟩ := hz
    have h := he t ht x hx
    rw [matrixLap_complexHeatMatrix] at h
    simpa only [u, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using h
  refine ⟨u, ?_, ⟨?_, fun p hp ↦ (hd _ hp.1 _ hp.2).differentiableAt⟩, hd, ?_⟩
  · funext z
    simp [u, hv0]
  · intro p hp
    have hm' : L.symm p.space ∈ Metric.closedBall x₀ (s : ℝ) := by
      obtain ⟨x,hx,heq⟩ := hp.2
      rwa [← heq, ContinuousLinearEquiv.symm_apply_apply]
    exact (hv.1 (parabolicPoint p.time (L.symm p.space)) ⟨hp.1, hm'⟩).comp p.space
      L.symm.contDiff.contDiffAt
  · have hu : (fun t ↦ u t ∘ L) = v := by
      funext t x
      simp [u]
    rwa [hu]

end KAWA
