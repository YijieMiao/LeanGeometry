module

public import DefectTransfer
import Mathlib.Util.AssertNoSorry

/-!
# Independent client for transfer to the global forcing space

Choose the local error budget before the time length and forcing.
Recover the actual chart defect on the short cylinder and zero off its
spatial support, with an arbitrarily small relative graph norm.
-/

public section
namespace KAWA.DefectTransferClient

open Set KAWA.Cutoff
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal Manifold ContDiff

assert_no_sorry KAWA.exists_chartForcing_of_controlled_support
assert_no_sorry KAWA.exists_chartForcing_of_local_defect

variable {n : ℕ} {ι : Type*} [Fintype ι] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  [T2Space X] [CompactSpace X] {α : ℝ≥0}
  {e : X → Chart n X} {K : X → Set (Fin n → ℂ)}
  (L : EuclideanSpace ℝ ι ≃L[ℝ] (Fin n → ℂ))
  (x₀ : EuclideanSpace ℝ ι) (r : ℝ≥0) (s : Finset X)
  (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
  (ha : 0 < α) (hl : α ≤ 1) (a : Chart n X)
  (hm : MapsTo L (Metric.closedBall x₀ (r : ℝ)) a.val.target)
  {S : Set X} (hs : IsCompact S)
  (hi : ∀ x ∈ S, x ∈ a.val.source ∧ L.symm (a.val x) ∈ Metric.ball x₀ (r : ℝ))

local notation "EU" => EuclideanSpace ℝ ι
local notation "J" => Icc (0 : ℝ) 1
local notation "G" => chartForcing s e K (α : ℝ)

include hK ha hl hs hi

example :
    ∃ C : ℝ, 0 < C ∧ ∀ (T E : ℝ≥0) (H : X × ℝ → ℝ),
      (∀ x ∉ S, ∀ t ∈ Icc 0 (T : ℝ), H (x,t) = 0) →
      Controlled α E (cylinder x₀ r T) (fun p ↦ H (a.val.symm (L p.space),p.time)) →
      ∃ d : ↥G, ‖d‖ ≤ C * (E : ℝ) ∧
        ∀ x, ∀ t : ↥J, d.val.1 (x,t) = H (x,projIcc 0 (T : ℝ) T.coe_nonneg t.val) :=
  exists_chartForcing_of_controlled_support L x₀ r s hK ha hl a hs hi

include hm

example :
    ∃ C : ℝ, 0 < C ∧ ∀ (T E : ℝ≥0) (g : ParabolicPoint EU → ℝ),
      Controlled α E (cylinder x₀ r T) g →
      (∀ p ∈ cylinder x₀ r T, a.val.symm (L p.space) ∉ S → g p = 0) →
      ∃ d : ↥G, ‖d‖ ≤ C * (E : ℝ) ∧
        (∀ x ∉ S, ∀ t : ↥J, d.val.1 (x,t) = 0) ∧
        ∀ y ∈ Metric.closedBall x₀ (r : ℝ), ∀ t : ↥J,
          d.val.1 (a.val.symm (L y),t) = g (parabolicPoint
            (projIcc 0 (T : ℝ) T.coe_nonneg t.val) y) :=
  exists_chartForcing_of_local_defect L x₀ r s hK ha hl a hm hs hi

theorem transfer_small_defect {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ (T : ℝ≥0) (f : ↥G) (g : ParabolicPoint EU → ℝ),
      Controlled α (ε * ‖f‖₊) (cylinder x₀ r T) g →
      (∀ p ∈ cylinder x₀ r T, a.val.symm (L p.space) ∉ S → g p = 0) →
      ∃ d : ↥G, ‖d‖ ≤ η * ‖f‖ ∧
        (∀ x ∉ S, ∀ t : ↥J, d.val.1 (x,t) = 0) ∧
        ∀ y ∈ Metric.closedBall x₀ (r : ℝ), ∀ t : ↥J, t.val ≤ T →
          d.val.1 (a.val.symm (L y),t) = g (parabolicPoint t.val y) := by
  obtain ⟨C,hC,H⟩ := exists_chartForcing_of_local_defect L x₀ r s hK ha hl a hm hs hi
  let ε : ℝ≥0 := ⟨η / C,(div_pos hη hC).le⟩
  refine ⟨ε,show 0 < η / C from div_pos hη hC,?_⟩
  intro T f g hg hz
  obtain ⟨d,hd,hsupp,he⟩ := H T (ε * ‖f‖₊) g hg hz
  refine ⟨d,hd.trans_eq ?_,hsupp,?_⟩
  · rw [NNReal.coe_mul,coe_nnNorm,← mul_assoc,show (ε : ℝ) = η / C from rfl,
      mul_div_cancel₀ _ hC.ne']
  · intro y hy t ht
    have hm' : t.val ∈ Icc 0 (T : ℝ) := ⟨t.property.1,ht⟩
    simpa only [projIcc_of_mem T.coe_nonneg hm'] using he y hy t

assert_no_sorry KAWA.DefectTransferClient.transfer_small_defect

end KAWA.DefectTransferClient
