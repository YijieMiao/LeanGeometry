module

public import ChartCorrection
import all ChartCorrection

/-!
# Correcting localized solutions on a common short interval

Discarding the equation after the chosen time is implemented by adding a
closed subspace of defects. The graph norm of the discarded part need
not be small. The constants for individual charts can depend on the
time chosen before receiving the forcing.
-/

public section
namespace KAWA
open Set Filter LeanGeometry
open scoped Topology Manifold ContDiff
set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1800000

private theorem correct_observations {E F R : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (p : R → F →L[ℝ] ℝ) {C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ y, ∃ x d, ‖x‖ ≤ C * ‖y‖ ∧ ‖d‖ ≤ r * ‖y‖ ∧
      ∀ q, p q (T x) = p q y + p q d) :
    ∀ y, ∃ x, ∀ q, p q (T x) = p q y := by
  let S : Submodule ℝ F := ⨅ q, LinearMap.ker (p q).toLinearMap
  have mem (f : F) : f ∈ S ↔ ∀ q, p q f = 0 :=
    Submodule.mem_iInf _
  have hclosed : IsClosed (S : Set F) := by
    change IsClosed {f | f ∈ S}
    simp only [mem,ofPred_forall]
    exact isClosed_iInter fun q ↦ isClosed_eq (p q).continuous continuous_const
  have : CompleteSpace ↥S := hclosed.completeSpace_coe
  let B : E × ↥S →L[ℝ] F := T.coprod S.subtypeL
  have H : Function.Surjective B := by
    refine correct_source B (C := max C (1 + r + ‖T‖ * C)) (le_max_of_le_left hC) hr hr' ?_
    intro y
    obtain ⟨x,d,hx,hd,he⟩ := h y
    have hs : y + d - T x ∈ S := (mem _).mpr (fun q ↦ by rw [map_sub,map_add,he,sub_self])
    refine ⟨(x,⟨_,hs⟩),?_,?_⟩
    · rw [Prod.norm_def,max_mul_of_nonneg _ _ (norm_nonneg _)]
      apply max_le (hx.trans (le_max_left _ _))
      apply le_max_of_le_right
      change ‖y + d - T x‖ ≤ _
      rw [add_mul,add_mul,one_mul,mul_assoc]
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add le_rfl hd))
        ((T.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))))
    · change ‖y - (T x + (y + d - T x))‖ ≤ _
      rw [add_sub_cancel,← sub_sub,sub_self,zero_sub,norm_neg]
      exact hd
  intro y
  obtain ⟨⟨x,d⟩,hx⟩ := H y
  refine ⟨x,fun q ↦ ?_⟩
  change T x + d.val = y at hx
  rw [← hx,map_add,(mem d.val).mp d.property q,add_zero]

private theorem sum_observations {E F R ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (p : R → F →L[ℝ] ℝ)
    (ρ : ι → R → ℝ) (hρ : ∀ x, ∑ i, ρ i x = 1)
    (C r : ι → ℝ) (hC : ∀ i, 0 ≤ C i) (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i < 1)
    (hl : ∀ i, ∀ f : F, ∃ u : E, ∃ d : F,
        ‖u‖ ≤ C i * ‖f‖ ∧ ‖d‖ ≤ r i * ‖f‖ ∧
        ∀ x, p x (T u) = ρ i x * p x f + p x d) :
    ∀ f, ∃ u, ∀ x, p x (T u) = p x f := by
    refine correct_observations T p (Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hC i))
      (Finset.sum_nonneg (fun i _ ↦ hr i)) hs ?_
    intro f
    choose u d hu hd he using fun i ↦ hl i f
    refine ⟨∑ i, u i, ∑ i, d i,?_,?_,?_⟩
    · rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hu i)
    · rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hd i)
    intro x
    have hi (i) : p x (T (u i)) = ρ i x * p x f + p x (d i) :=
      he i x
    rw [map_sum,map_sum,map_sum]
    simp_rw [hi]
    rw [Finset.sum_add_distrib,← Finset.sum_mul,hρ,one_mul]

local notation "J" => (Icc (0 : ℝ) 1)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
  {α S : ℝ} {w : ℝ → ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "P" => ChartPoints s K
local notation "D" => (potentialDomain s e K U α)
local notation "G" => (chartForcing s e K α)
local notation "H" => (chartPieces s K α)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "π" => (chartPoint (s := s) (K := K) e)

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
/-- A partition with small errors on a closed initial interval suffices.
Each chart contributes a global potential. Its equation is tested only
on the short interval, and the errors can be extended arbitrarily
provided they retain their bounds. -/
theorem solve_on_initial_interval
    (hα : 0 < α) (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (T : ↥D →L[ℝ] ↥G) (δ : ℝ)
    {ι : Type*} [Fintype ι] (ρ : ι → X → ℝ) (hρ : ∀ x, ∑ i, ρ i x = 1)
    (C r : ι → ℝ) (hC : ∀ i, 0 ≤ C i) (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i < 1)
    (hl : ∀ i, ∀ f : ↥G, ∃ u : ↥D, ∃ d : ↥G,
        ‖u‖ ≤ C i * ‖f‖ ∧ ‖d‖ ≤ r i * ‖f‖ ∧
        ∀ p : P, p.2.val.1 ≤ δ →
          (T u).val.1 (π p) = ρ i (π p).1 * f.val.1 (π p) + d.val.1 (π p)) :
    ∀ f : ↥G, ∃ u : ↥D, ∀ p : P, p.2.val.1 ≤ δ → (T u).val.1 (π p) = f.val.1 (π p) := by
  have := potentialDomain_complete hc hα ho hk
  let R := {p : P // p.2.val.1 ≤ δ}
  let p (x : R) : ↥G →L[ℝ] ℝ :=
    { toFun := fun y ↦ y.val.1 (π x.val)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (lp.lipschitzWith_one_eval ⊤ (π x.val)).continuous.comp
        continuous_subtype_val.fst }
  have sol := sum_observations T p (fun i x ↦ ρ i (π x.val).1) (fun _ ↦ hρ _)
    C r hC hr hs (fun i f ↦ (hl i f).elim fun u hu ↦ hu.elim fun d hd ↦
      ⟨u,d,hd.1,hd.2.1,fun x ↦ hd.2.2 x.val x.property⟩)
  exact fun f ↦ (sol f).elim fun u hu ↦ ⟨u,fun x hx ↦ hu ⟨x,hx⟩⟩

end KAWA
