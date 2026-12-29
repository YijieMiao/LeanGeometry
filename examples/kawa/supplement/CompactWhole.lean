module

public import UniformFreezeCompact
import all UniformFreezeCompact
import all FreezeInteriorVector
import Mathlib.Tactic.Ring

/-!
# Uniform whole-space estimates for vector-valued solutions

Auxiliary parabolic estimates for Tosatti, KAWA, Theorem 3.11, p. 23.
An arbitrary bounded vector-valued solution is tested by contractive
functionals. Comparison is needed only in the scalar theorem. The compact
matrix family is covered by finitely many perturbation neighborhoods,
so neither a continuous family of Schauder constants nor a gradient
estimate on the given solution is needed.
-/

noncomputable section
namespace KAWA.Cutoff
open Set Filter Matrix KAWA.Perturbed
open scoped Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
variable {α C D : ℝ≥0} {T B : ℝ}
local notation "EU" => EuclideanSpace ℝ n
local notation "M" => Matrix n n ℝ
local notation "Q(" t ")" => parabolicCylinder (Icc (0 : ℝ) t) (univ : Set EU)

/-- Scalar perturbation estimate applied to an arbitrary real normed
target space. The bound on the solution only enters the comparison proof.
The final estimate is linear in the forcing norm alone. -/
public theorem vector_whole_hessian {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ha : 0 < α) (hl : α < 1) (hT : 0 < T) (ht₁ : T ≤ 1)
    (A : M) (hA : A.PosDef) (a : ℝ → EU → M)
    (hap : ∀ t ∈ Icc 0 T, ∀ x, (a t x).PosDef)
    (hab : ∀ i j, Controlled α D Q(T) (fun p => a p.time p.space i j - A i j))
    (hk : perturbationFactor A hA α D 1 < 1)
    (u f : ℝ → EU → W) (hz : u 0 = 0)
    (hu : ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ B)
    (hc : ContinuousOn (fun p : ParabolicPoint EU => u p.time p.space) Q(T))
    (hs : ∀ t ∈ Icc 0 T, ∀ x, ContDiffAt ℝ 2 (u t) x)
    (ht : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => u r x)
      (matrixLap (a t x) (fderiv ℝ (fderiv ℝ (u t)) x) + f t x) (Icc 0 T) t)
    (hf : Controlled α C Q(T) (fun p => f p.time p.space)) :
    Controlled α (C / (1 - perturbationFactor A hA α D 1) *
      spdHeatPotentialSchauderConst A hA α 1 1 1) Q(T)
      (fun p => fderiv ℝ (fderiv ℝ (u p.time)) p.space) := by
  refine test_hessian (u := u) (fun p hp => hs p.time hp.1 p.space) ?_
  intro l hL
  have bound (w : W) : ‖l w‖ ≤ ‖w‖ :=
    (l.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  refine Frozen.whole_perturbed_hessian (B := B) ha hl hT ht₁ A hA a hap hab hk
    (fun t => l ∘ u t) (fun t => l ∘ f t) (by ext; simp [hz])
    (fun t h x => (bound _).trans (hu t h x)) (l.continuous.comp_continuousOn hc)
    (fun t h x => l.contDiff.contDiffAt.comp _ (hs t h x)) ?_ ?_
  · intro t h x
    have eq : matrixLap (a t x) (fderiv ℝ (fderiv ℝ (l ∘ u t)) x) =
        l (matrixLap (a t x) (fderiv ℝ (fderiv ℝ (u t)) x)) := by
      simp only [matrixLap,map_sum,map_smul,hess_test l (hs t h x)]
    rw [eq,Function.comp_apply,← map_add]
    exact l.hasFDerivAt.comp_hasDerivWithinAt _ (ht t h x)
  · refine contract_control hf (fun _ _ => bound _) ?_
    intro p hp q hq
    exact (map_sub l _ _) ▸ bound (f p.time p.space - f q.time q.space)

/-- A compact positive definite reference family admits a single positive
tolerance and a single whole-space Hessian estimate. The reference matrix
in the family need not equal the coefficient at any prescribed point. The
time interval, target space, and solution are chosen after both constants. -/
public theorem compact_whole_hessian (K : Set M) (hc : IsCompact K)
    (hK : ∀ A ∈ K, A.PosDef) (ha : 0 < α) (hl : α < 1) :
    ∃ D : ℝ≥0, 0 < D ∧ ∃ H : ℝ≥0,
    ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ A ∈ K, ∀ a : ℝ → EU → M,
      (∀ t ∈ Icc 0 T, ∀ x, (a t x).PosDef) →
      (∀ i j, Controlled α D Q(T) (fun p => a p.time p.space i j - A i j)) →
      ∀ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W],
      ∀ C : ℝ≥0, ∀ B : ℝ, ∀ u f : ℝ → EU → W, u 0 = 0 →
      (∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ B) →
      ContinuousOn (fun p : ParabolicPoint EU => u p.time p.space) Q(T) →
      (∀ t ∈ Icc 0 T, ∀ x, ContDiffAt ℝ 2 (u t) x) →
      (∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => u r x)
        (matrixLap (a t x) (fderiv ℝ (fderiv ℝ (u t)) x) + f t x) (Icc 0 T) t) →
      Controlled α C Q(T) (fun p => f p.time p.space) →
      Controlled α (H*C) Q(T) (fun p => fderiv ℝ (fderiv ℝ (u p.time)) p.space) := by
  classical
  choose d hd hk using fun A : ↥K => perturbation_margin A.val (hK _ A.property) α
  obtain ⟨s,hs⟩ := finite_boxes K hc d hd
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ≥0), ∀ A ∈ s, δ < d A := by
    refine (eventually_all_finset s).mpr fun A _ => ?_
    exact mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hd A))
  obtain ⟨D,hD,hD'⟩ := (hsmall.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  let J := fun A : ↥K => (1 - perturbationFactor A.val (hK _ A.property) α (d A + d A) 1)⁻¹ *
    spdHeatPotentialSchauderConst A.val (hK _ A.property) α 1 1 1
  refine ⟨D,hD'.1,s.sup J,?_⟩
  intro T hT ht₁ A hA a hap hab W _ _ C B u f hz hu hcu hsu ht hf
  obtain ⟨A',hA',he⟩ := hs A hA
  have hb (i j : n) : Controlled α (d A' + d A') Q(T)
      (fun p => a p.time p.space i j - A'.val i j) :=
    change_center (hab i j) (hD A' hA').le (he i j).le
  have hw := vector_whole_hessian ha hl hT ht₁ A'.val (hK _ A'.property) a hap hb (hk A')
    u f hz hu hcu hsu ht hf
  refine hw.mono Subset.rfl (le_trans ?_
    (mul_le_mul_of_nonneg_right (Finset.le_sup (f := J) hA') (show 0 ≤ C by positivity)))
  unfold J
  rw [div_eq_mul_inv]
  exact le_of_eq (by ring)

end KAWA.Cutoff
