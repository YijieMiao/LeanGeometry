module

public import SmoothResidual
public import YLinear
import LeanGeometry.KahlerRicciFlow.HeatChart

/-! # Chart independence of the positive logarithmic determinant equation

For a twice differentiable potential both the background and perturbed
matrices transform by the same Hermitian congruence. Their determinants
acquire the same nonzero real factor. No smooth global Hessian form is
needed.
-/

public section
noncomputable section
namespace KAWA.Elliptic
open Filter Set LeanGeometry
open scoped Topology Manifold ContDiff NNReal Matrix.Norms.Elementwise
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 480000
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "G" => (chartForcing s e K a)
local notation "D" => (potentialDomain s e K U a)
local notation "P" => ChartPoints s K
local notation "π" => (chartPoint (s := s) (K := K) e)
local notation "T" => (potentialTime (s := s) (e := e) (K := K) (U := U) (α := a))
local notation "τ" => (Subtype.mk 1 (right_mem_Icc.mpr zero_le_one) : ↥J)
open scoped ComplexOrder
open KAWA.Mass
variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

open Matrix

private theorem pullback_det_re (R A : Matrix (Fin n) (Fin n) ℂ) :
    (Rᴴ * A * R).det.re = Complex.normSq R.det * A.det.re := by
  have he : (Rᴴ * A * R).det = (Complex.normSq R.det : ℂ) * A.det := by
    rw [det_mul, det_mul, det_conjTranspose, Complex.star_def, Complex.normSq_eq_conj_mul_self]
    exact mul_right_comm _ _ _
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem pullback_slice (R A B : Matrix (Fin n) (Fin n) ℂ)
    (ha : (Rᴴ * A * R).PosDef) (hb : (A + B).PosDef) :
    (Rᴴ * A * R + Rᴴ * B * R).PosDef ∧
      (Rᴴ * A * R + Rᴴ * B * R).det.re / (Rᴴ * A * R).det.re =
        (A + B).det.re / A.det.re := by
  have hd : IsUnit R.det := by
    have h := ha.det_pos.ne'
    rw [det_mul] at h
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h)
  have hn := (Complex.pos_iff.mp ha.det_pos).1.ne'
  rw [pullback_det_re] at hn
  rw [← Matrix.add_mul, ← Matrix.mul_add]
  refine ⟨hb.conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr (R.isUnit_iff_isUnit_det.mpr hd)), ?_⟩
  rw [pullback_det_re, pullback_det_re, mul_div_mul_left _ _ (left_ne_zero_of_mul hn)]

/-- The positive logarithmic determinant equation on the finite cover holds
in every holomorphic chart for a C² potential and any prescribed right side. -/
theorem positive_slices_global (hp : IsKahler p)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (u f : X → ℝ)
    (hs : ∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z)
    (h : ∀ i : ↥s, ∀ z ∈ K i,
      (metricMatrix p (e i) z + chartLevi u (e i) z).PosDef ∧
      Real.log ((metricMatrix p (e i) z + chartLevi u (e i) z).det.re /
        (metricMatrix p (e i) z).det.re) = f ((e i).val.symm z)) :
    ∀ j : Chart n X, ∀ z ∈ j.val.target, (metricMatrix p j z + chartLevi u j z).PosDef ∧
      Real.log ((metricMatrix p j z + chartLevi u j z).det.re / (metricMatrix p j z).det.re) =
        f (j.val.symm z) := by
  intro j z hz
  obtain ⟨i, hi, hx, hy⟩ := hc (j.val.symm z)
  have hmem := interior_subset hy
  have hu := hs (e i) _ ((hK i).2 hmem)
  obtain ⟨hpos, heq⟩ := h ⟨i, hi⟩ _ hmem
  change Real.log ((metricMatrix p (e i) ((e i).val (j.val.symm z)) +
    chartLevi u (e i) ((e i).val (j.val.symm z))).det.re /
      (metricMatrix p (e i) ((e i).val (j.val.symm z))).det.re) =
        f ((e i).val.symm ((e i).val (j.val.symm z))) at heq
  rw [(e i).val.left_inv hx] at heq
  have hbase := metricMatrix_posDef hp j hz
  rw [metricMatrix_change p j (e i) hz hx] at hbase ⊢
  rw [chartLevi_change j (e i) hz hx hu]
  obtain ⟨hplus, hratio⟩ := pullback_slice _ _ _ hbase hpos
  exact ⟨hplus, (congrArg Real.log hratio).trans heq⟩

end KAWA.Elliptic
