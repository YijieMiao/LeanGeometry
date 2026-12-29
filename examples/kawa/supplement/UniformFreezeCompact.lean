module

public import UniformFreeze
import Mathlib.Topology.Instances.Matrix

/-!
# Choosing a common radius and interior estimate on a compact matrix family

The frozen value may be any member of the given compact set. Each remaining
coefficient must be positive definite on the cylinder and satisfy a common
modulus of continuity. No covering choices depend on the solution.
-/

noncomputable section
namespace KAWA.Cutoff
open Set Filter Matrix KAWA.Perturbed
open scoped Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1024

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
variable {α C D : ℝ≥0}
local notation "EU" => EuclideanSpace ℝ n
local notation "M" => Matrix n n ℝ

omit [Nonempty n] in
private theorem perturbation_margin (A : M) (hA : A.PosDef) (α : ℝ≥0) :
    ∃ d : ℝ≥0, 0 < d ∧ perturbationFactor A hA α (d+d) 1 < 1 := by
  let k := fun d : ℝ≥0 => perturbationFactor A hA α (d+d) 1
  have hc : Continuous k := by
    unfold k perturbationFactor
    exact (continuous_const.mul (continuous_id.add continuous_id)).mul continuous_const
  have hz : k 0 < 1 := by simp [k,perturbationFactor]
  have hk : ∀ᶠ d in 𝓝[>] (0 : ℝ≥0), k d < 1 :=
    hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds hz)
  obtain ⟨d,hd,he⟩ := (hk.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  exact ⟨d,he.1,hd⟩

omit [DecidableEq n] [Nonempty n] in
private theorem finite_boxes (K : Set M) (hc : IsCompact K) (d : ↥K → ℝ≥0)
    (hd : ∀ A, 0 < d A) :
    ∃ s : Finset ↥K, ∀ B ∈ K, ∃ A ∈ s, ∀ i j, ‖B i j - A.val i j‖ < d A := by
  let U := fun A : ↥K => ⋂ i, ⋂ j, {B : M | ‖B i j - A.val i j‖ < d A}
  have ho (A : ↥K) : IsOpen (U A) := by
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    exact isOpen_lt (((continuous_id.matrix_elem i j).sub continuous_const).norm) continuous_const
  have hK : K ⊆ ⋃ A, U A := by
    intro B hB
    refine mem_iUnion.mpr ⟨⟨B,hB⟩,mem_iInter.mpr fun i => mem_iInter.mpr fun j => ?_⟩
    change ‖B i j - B i j‖ < d ⟨B,hB⟩
    rw [sub_self,norm_zero]
    exact hd _
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U ho hK
  refine ⟨s,?_⟩
  intro B hB
  obtain ⟨A,hA,h⟩ := mem_iUnion₂.mp (hs hB)
  exact ⟨A,hA,fun i j => mem_iInter.mp (mem_iInter.mp h i) j⟩

private theorem change_center {E : Type*} [NormedAddCommGroup E]
    {S : Set (ParabolicPoint E)} {g : ParabolicPoint E → ℝ} {a b : ℝ}
    (hg : Controlled α C S (fun p => g p - b)) (hc : C ≤ D) (hd : ‖b - a‖ ≤ D) :
    Controlled α (D+D) S (fun p => g p - a) := by
  constructor
  · intro p hp
    dsimp only
    rw [← sub_add_sub_cancel (g p) b a]
    exact (norm_add_le _ _).trans
      (add_le_add ((hg.1 p hp).trans (NNReal.coe_le_coe.mpr hc)) hd)
  · have he : HolderWith C α (S.domRestrict fun p => g p - a) := by
      intro p q
      simpa only [Set.domRestrict_apply,edist_sub_right] using hg.2 p q
    exact he.mono (hc.trans (le_add_right le_rfl))

/-- A single positive perturbation tolerance works throughout the compact
set of initial centre matrices. The cost is uniform in the frozen value,
the cylinder centre, the time length and the normed target space. -/
public theorem compact_perturbed_hessian (K : Set M) (hc : IsCompact K)
    (hK : ∀ A ∈ K, A.PosDef) (ha : 0 < α) (hl : α < 1) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ R r : ℝ≥0, r < R →
    ∃ H : ℝ≥0, ∀ x : EU, ∀ T : ℝ≥0, 0 < T → T ≤ 1 → ∀ a : ℝ → EU → M,
      a 0 x ∈ K → (∀ p ∈ cylinder x R T, (a p.time p.space).PosDef) →
      (∀ i j, Controlled α D (cylinder x R T) (fun p => a p.time p.space i j - a 0 x i j)) →
      ∀ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W],
      ∀ C : ℝ≥0, ∀ u f : ℝ → EU → W,
      (∀ y ∈ Metric.closedBall x (R : ℝ), u 0 y = 0) →
      Controlled α C (cylinder x R T) (lower u) →
      Controlled α C (cylinder x R T) (fun p => f p.time p.space) →
      (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (u p.time) p.space ∧
        HasDerivWithinAt (fun t => u t p.space)
          (matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (u p.time)) p.space) +
            f p.time p.space) (Icc 0 T) p.time) →
      Controlled α (H * C) (cylinder x r T)
        (fun p => fderiv ℝ (fderiv ℝ (u p.time)) p.space) := by
  classical
  choose d hd hk using fun A : ↥K => perturbation_margin A.val (hK _ A.property) α
  obtain ⟨s,hs⟩ := finite_boxes K hc d hd
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ≥0), ∀ A ∈ s, δ < d A := by
    refine (eventually_all_finset s).mpr fun A _ => ?_
    exact mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hd A))
  obtain ⟨D,hD,hD'⟩ := (hsmall.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  refine ⟨D,hD'.1,?_⟩
  intro R r hr
  choose B hB using fun A : ↥K =>
    uniform_perturbed_hessian_vector A.val (hK _ A.property) ha hl hr (hk A)
  refine ⟨s.sup B,?_⟩
  intro x T hT ht a hz hap hab W _ _ C u f hu₀ hu hf hpde
  obtain ⟨A,hA,he⟩ := hs _ hz
  have hb (i j : n) : Controlled α (d A + d A) (cylinder x R T)
      (fun p => a p.time p.space i j - A.val i j) :=
    change_center (hab i j) (hD A hA).le (he i j).le
  exact (hB A x T hT ht a hap hb C u f hu₀ hu hf hpde).mono Subset.rfl
    (mul_le_mul_of_nonneg_right (Finset.le_sup hA) (by positivity))

/-- For a compact set of positive definite initial centre matrices and
fixed parabolic Lipschitz bound, all sufficiently small radii admit the
same cost for every allowed centre, coefficient field and lifespan on
that scale. No Hessian estimate is required as input. -/
public theorem compact_small_cylinder_hessian (K : Set M) (hc : IsCompact K)
    (hK : ∀ A ∈ K, A.PosDef) (ha : 0 < α) (hl : α < 1) (L : ℝ≥0) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ≥0), ∀ r : ℝ≥0, r < R →
    ∃ H : ℝ≥0, ∀ x : EU, ∀ T : ℝ≥0, 0 < T → T ≤ R^2 → ∀ a : ℝ → EU → M,
      a 0 x ∈ K → (∀ p ∈ cylinder x R T, (a p.time p.space).PosDef) →
      (∀ i j, LipschitzOnWith L (fun p : ParabolicPoint EU => a p.time p.space i j)
        (cylinder x R T)) →
      ∀ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W],
      ∀ C : ℝ≥0, ∀ u f : ℝ → EU → W,
      (∀ y ∈ Metric.closedBall x (R : ℝ), u 0 y = 0) →
      Controlled α C (cylinder x R T) (lower u) →
      Controlled α C (cylinder x R T) (fun p => f p.time p.space) →
      (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (u p.time) p.space ∧
        HasDerivWithinAt (fun t => u t p.space)
          (matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (u p.time)) p.space) +
            f p.time p.space) (Icc 0 T) p.time) →
      Controlled α (H * C) (cylinder x r T)
        (fun p => fderiv ℝ (fderiv ℝ (u p.time)) p.space) := by
  obtain ⟨D,hD,h⟩ := compact_perturbed_hessian K hc hK ha hl
  have hsq : Tendsto (fun R : ℝ≥0 => R^2) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ≥0) (x := 𝓝 0)).pow 2
  have hlim : Tendsto (fun R : ℝ≥0 => gain α (R^2) * L) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_apply,zero_mul] using ((gain_tendsto hl).comp hsq).mul_const L
  have hsmall : ∀ᶠ R in 𝓝[>] (0 : ℝ≥0), gain α (R^2) * L < D :=
    (hlim.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hD)
  filter_upwards [hsmall,Ioo_mem_nhdsGT zero_lt_one] with R hR hR'
  intro r hr
  obtain ⟨H,hH⟩ := h R r hr
  refine ⟨H,?_⟩
  intro x T hT ht a hz hap hab
  refine hH x T hT (ht.trans (pow_le_one₀ (by positivity) hR'.2.le)) a hz hap ?_
  intro i j
  exact (control_sub_center x hl.le ht (hab i j)).mono Subset.rfl hR.le

/-- Choose a common radius below any given ceiling. The same radius
and constant yield a concentric half-ball estimate for all solutions. -/
public theorem exists_compact_hessian_radius (K : Set M) (hc : IsCompact K)
    (hK : ∀ A ∈ K, A.PosDef) (ha : 0 < α) (hl : α < 1) (L : ℝ≥0)
    {R₀ : ℝ≥0} (hR₀ : 0 < R₀) :
    ∃ R : ℝ≥0, 0 < R ∧ R < R₀ ∧
    ∃ H : ℝ≥0, ∀ x : EU, ∀ T : ℝ≥0, 0 < T → T ≤ R^2 → ∀ a : ℝ → EU → M,
      a 0 x ∈ K → (∀ p ∈ cylinder x R T, (a p.time p.space).PosDef) →
      (∀ i j, LipschitzOnWith L (fun p : ParabolicPoint EU => a p.time p.space i j)
        (cylinder x R T)) →
      ∀ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W],
      ∀ C : ℝ≥0, ∀ u f : ℝ → EU → W,
      (∀ y ∈ Metric.closedBall x (R : ℝ), u 0 y = 0) →
      Controlled α C (cylinder x R T) (lower u) →
      Controlled α C (cylinder x R T) (fun p => f p.time p.space) →
      (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (u p.time) p.space ∧
        HasDerivWithinAt (fun t => u t p.space)
          (matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (u p.time)) p.space) +
            f p.time p.space) (Icc 0 T) p.time) →
      Controlled α (H * C) (cylinder x (R/2) T)
        (fun p => fderiv ℝ (fderiv ℝ (u p.time)) p.space) := by
  obtain ⟨R,hR,hR'⟩ := ((compact_small_cylinder_hessian K hc hK ha hl L).and
    (Ioo_mem_nhdsGT hR₀)).exists
  exact ⟨R,hR'.1,hR'.2,hR (R/2) (half_lt_self hR'.1)⟩

end KAWA.Cutoff
