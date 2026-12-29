module

public import CTRegularSequence
public import LeanGeometry.Geometry.Kahler.PositiveForms
import Mathlib.Tactic.Ring

/-!
# Strictly positive regularizations in KAWA complex coordinates

Recover a Hermitian matrix in the antiholomorphic-row convention from a
J-invariant alternating form. For a current with a strict Euclidean lower bound
this gives local smooth closed positive definite forms with the same bound.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric TopologicalSpace MeasureTheory Complex Matrix
open scoped ContDiff Distributions ComplexOrder

namespace KAWA.LocalRegularization

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "W" => (V [⋀^Fin 2]→L[ℝ] ℝ)

/-- Multiplication by i as a real linear operator. -/
def rotation (n : ℕ) : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) :=
  I • LinearMap.id

@[simp] theorem rotation_apply (v : V) : rotation n v = I • v := rfl

theorem rotation_sq (v : V) : rotation n (rotation n v) = -v := by
  rw [rotation_apply, rotation_apply, smul_smul, I_mul_I, neg_one_smul]

/-- Invariance under the standard complex structure gives exactly the
Hermitian presentation used by the closed-forms library. -/
theorem exists_hermitian_matrix (A : W) (hA : ∀ u v : V, A ![I • u, I • v] = A ![u, v]) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧
      ∀ u v : V, A ![u, v] = 2 * (star u ⬝ᵥ (H *ᵥ v)).im := by
  let J : V →L[ℝ] V := LinearMap.toContinuousLinearMap (rotation n)
  let B := ((ContinuousLinearMap.compL ℝ V V ℝ).flip J).comp (pair A)
  have he (u v : V) : B u v = pair A u (I • v) := rfl
  have hi (u v : V) : pair A (I • u) (I • v) = pair A u v := by
    rw [pair_apply, pair_apply, hA]
  have hs (u v : V) : B u v = B v u := by
    have h := hi u (I • v)
    rw [smul_smul, I_mul_I, neg_one_smul, map_neg, pair_skew A v (I • u), neg_neg] at h
    exact h.symm
  refine ⟨leviMatrix B, ?_, ?_⟩
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    let u : V := Pi.single i 1
    let v : V := Pi.single j 1
    change star (leviValue B v u) = leviValue B u v
    apply Complex.ext
    · simp only [leviValue, Complex.star_def, conj_re]
      rw [hs v u, hs (I • v) (I • u)]
    · simp only [leviValue, Complex.star_def, conj_im]
      rw [hs (I • v) u, hs v (I • u)]
      ring
  · intro u v
    rw [dotProduct_leviMatrix]
    simp only [leviValue, he, hi, smul_smul, I_mul_I, neg_one_smul, map_neg, pair_apply]
    ring

namespace PositiveCurrent

variable {Ω : Opens (Fin n → ℂ)} (μ : Measure (Fin n → ℂ)) [μ.IsAddHaarMeasure]
  (T : PositiveCurrent Ω (rotation n))

/-- Local smooth Kähler forms approximating a current with a uniform strictly
positive distributional lower bound in the complex chart. -/
theorem exists_strict_regularization (hT : T.IsClosed)
    {K : Set V} (hK : IsCompact K) (hΩ : K ⊆ Ω) {ε : ℝ} (hε : 0 < ε)
    (hlower : ∀ v : V, ∀ φ : 𝓓(Ω, ℝ), (∀ y, 0 ≤ φ y) →
      ε * ‖v‖ ^ 2 * (∫ y, φ y ∂μ) ≤ T.act φ ![v, I • v]) :
    ∃ F : ℕ → V → W, (∀ i, ContDiff ℝ ∞ (F i)) ∧
      (∀ i, ∀ x ∈ K, extDeriv (F i) x = 0 ∧
        (∀ v : V, ε * ‖v‖ ^ 2 ≤ F i x ![v, I • v]) ∧
        ∃ H : Matrix (Fin n) (Fin n) ℂ, H.PosDef ∧
          ∀ u v : V, F i x ![u, v] = 2 * (star u ⬝ᵥ (H *ᵥ v)).im) ∧
      ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ K → ∀ z : Fin 2 → V,
        Tendsto (fun i ↦ ∫ x, φ x * F i x z ∂μ) atTop (𝓝 (T.act φ z)) := by
  obtain ⟨F, hF, hi, _, hc, hb, ht⟩ := T.exists_regularization μ hT hK hΩ
  refine ⟨F, hF, ?_, ht⟩
  intro i x hx
  have hl (v : V) : ε * ‖v‖ ^ 2 ≤ F i x ![v, I • v] :=
    hb v _ (hlower v) i x hx
  obtain ⟨H, hH, he⟩ := exists_hermitian_matrix (F i x) (hi i x)
  refine ⟨hc i x hx, hl, H, (positive_iff_posDef hH he).mp ?_, he⟩
  intro v hv
  exact (mul_pos hε (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hl v)

end PositiveCurrent
end KAWA.LocalRegularization
