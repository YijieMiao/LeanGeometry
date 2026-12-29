module

public import IntrinsicOrderFrame
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Uniform intrinsic bounds from coordinate bounds on a compact subchart

Tosatti, KAWA notes v5, Theorem 3.11, p. 23 and Sherman-Weinkove,
arXiv:1107.1853, Corollary 1.2, Section 5. This is the final change of
derivatives and norms in a chart. The single constant is chosen for
a fixed background before the field, the point and its coordinate
bound. The coordinate bounds themselves require separate estimates.
-/

public section
noncomputable section
namespace KAWA.RealChart
open Function Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)
local notation "Ten(" n ")" => (E [×n]→L[ℝ] ℝ)

/-- Regard a continuous real bilinear form as an ordinary two-tensor
with exactly the same operator norm. -/
@[expose] def bilinearTensor (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E →L[ℝ] E →L[ℝ] ℝ) →ₗᵢ[ℝ] (E [×2]→L[ℝ] ℝ) :=
  let L : (E →L[ℝ] E →L[ℝ] ℝ) →ₗᵢ[ℝ] (E →L[ℝ] (E [×1]→L[ℝ] ℝ)) :=
    (continuousMultilinearCurryFin1 ℝ E ℝ).symm.toLinearIsometry.postcomp
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ E) ℝ).symm.toLinearIsometry.comp L

theorem bilinearTensor_apply (b : Bilin) (v : Fin 2 → E) :
    bilinearTensor E b v = b (v 0) (v 1) := rfl

variable [FiniteDimensional ℝ E] {U K : Set E} {g : E → E →L[ℝ] E →L[ℝ] ℝ}
local notation "Ix" => Fin (Module.finrank ℝ E)

/-- The sum of the full tensor norms of all real Levi-Civita derivatives
through order k. All ranks m, including 0, 1 and 2, are allowed. -/
theorem exists_metricNorm_covariantJet_bound (ho : IsOpen U) (hk : IsCompact K)
    (hs : K ⊆ U) (hg : ContDiffOn ℝ ∞ g U)
    (h : ∀ x ∈ U, ∀ u v, g x u v = g x v u)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < g x v v) (m k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : E → Ten(m), ContDiffOn ℝ ∞ T U →
      ∀ x ∈ K, ∀ B : ℝ, 0 ≤ B → (∀ i ≤ k, ‖iteratedFDeriv ℝ i T x‖ ≤ B) →
      (∑ j ∈ Finset.range (k+1), metricNorm (g x) (covariantJet (christoffel g) T j x)) ≤
        C * B := by
  obtain ⟨L,hL,hunit⟩ := exists_metric_unit_bound hk (hg.continuousOn.mono hs)
    (fun x hx ↦ hp x (hs hx))
  obtain ⟨D,hD,hd⟩ := exists_covariantJet_bound ho hk hs (contDiffOn_christoffel ho hg hp) m k
  let c := fun j : ℕ ↦ Real.sqrt (Fintype.card (Fin (m+j) → Ix) : ℝ) * L^(m+j)
  have hc (j : ℕ) : 0 ≤ c j := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hL _)
  refine ⟨∑ j ∈ Finset.range (k+1), c j * D,
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j) hD,?_⟩
  intro T hT x hx B hB hb
  obtain ⟨e,he⟩ := exists_metric_frame (h x (hs hx)) (hp x (hs hx))
  have hv (i : Ix) : ‖e i‖ ≤ L := hunit x hx _ (by rw [he,ite_eq_left rfl])
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  rw [metricNorm_eq (hp x (hs hx)) e he,mul_assoc]
  exact (frameNorm_le _ _ hL hv).trans (mul_le_mul_of_nonneg_left
    (hd T hT x hx B hB hb j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (hc j))

/-- Direct application to real two-tensors represented by iterated
continuous linear maps. The metric, the time-dependent metric and the
associated Kähler form all have the required tensor rank. -/
theorem exists_real_bilinear_covariantJet_bound (ho : IsOpen U) (hk : IsCompact K)
    (hs : K ⊆ U) (hg : ContDiffOn ℝ ∞ g U)
    (h : ∀ x ∈ U, ∀ u v, g x u v = g x v u)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < g x v v) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : E → Bilin, ContDiffOn ℝ ∞ A U →
      ∀ x ∈ K, ∀ B : ℝ, 0 ≤ B → (∀ i ≤ k, ‖iteratedFDeriv ℝ i A x‖ ≤ B) →
      (∑ j ∈ Finset.range (k+1),
        metricNorm (g x) (covariantJet (christoffel g) (bilinearTensor E ∘ A) j x)) ≤
        C * B := by
  obtain ⟨C,hC,hc⟩ := exists_metricNorm_covariantJet_bound ho hk hs hg h hp 2 k
  refine ⟨C,hC,?_⟩
  intro A hA x hx B hB hb
  apply hc _ ((bilinearTensor E).contDiff.comp_contDiffOn hA) x hx B hB
  intro i hi
  rw [(bilinearTensor E).norm_iteratedFDeriv_comp_left (hA.contDiffAt (ho.mem_nhds (hs hx)))
    (by simp)]
  exact hb i hi

end KAWA.RealChart
