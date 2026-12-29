module

public import FreezeInteriorLocal
import DifferentialGeometry.Analysis.Schauder.Holder.Interpolation

/-!
# Freezing a parabolic Lipschitz coefficient field on small cylinders

The allowed radii depend on the frozen matrix and the Lipschitz constant,
independently of the solution and the length of the shorter time interval.
-/

noncomputable section
namespace KAWA.Cutoff
open Set Filter Matrix
open scoped Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open KAWA.Perturbed

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 1024

variable {α T R L : ℝ≥0}

/-- The sup and full Hölder bounds relative to a single frozen value,
with the same constant for every shorter time slab. -/
public theorem control_sub_center {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {v : ParabolicPoint E → F} (x : E) (ha : α ≤ 1) (ht : T ≤ R^2)
    (hl : LipschitzOnWith L v (cylinder x R T)) :
    Controlled α (gain α (R^2) * L) (cylinder x R T)
      (fun p => v p - v (parabolicPoint 0 x)) := by
  let S := cylinder x R T
  let q := parabolicPoint 0 x
  let d : ℝ≥0 := (R^2 : ℝ≥0) ^ (1/2 : ℝ)
  let w := fun p => v p - v q
  have hl' : LipschitzOnWith L w S := by
    intro p hp y hy
    simpa only [w,edist_sub_right] using hl hp hy
  have hq : q ∈ S := ⟨⟨le_rfl,T.coe_nonneg⟩,Metric.mem_closedBall_self R.coe_nonneg⟩
  have hn : ∀ p ∈ S, ‖w p‖ ≤ (d * L : ℝ≥0) := by
    intro p hp
    have hd : dist p q ≤ (d : ℝ) := by
      conv_lhs => lhs; rw [← parabolicPoint_time_space p]
      rw [show q = parabolicPoint 0 x from rfl, dist_parabolicPoint,
        sub_zero, abs_of_nonneg hp.1.1]
      dsimp only [d]
      rw [NNReal.coe_rpow]
      refine max_le (Real.rpow_le_rpow hp.1.1 (hp.1.2.trans (NNReal.coe_le_coe.mpr ht))
        (by norm_num)) ?_
      rw [NNReal.coe_pow,← Real.sqrt_eq_rpow,Real.sqrt_sq R.coe_nonneg]
      exact Metric.mem_closedBall.mp hp.2
    have hu := hl.dist_le_mul p hp q hq
    rw [dist_eq_norm] at hu
    rw [NNReal.coe_mul, mul_comm]
    exact hu.trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg)
  have hzero : HolderWith (2 * (d * L)) 0 (S.domRestrict w) :=
    holderWith_zero_of_norm_le (fun p => hn _ p.2)
  have hh := hl'.to_restrict.holderWith.interpolate hzero
    (show α + (1-α) = 1 from add_tsub_cancel_of_le ha)
  have heq : L ^ (α : ℝ) * (2 * (d * L)) ^ ((1 - α : ℝ≥0) : ℝ) =
      (2 * d) ^ (1 - (α : ℝ)) * L := by
    rw [NNReal.coe_sub ha, NNReal.coe_one, ← mul_assoc 2 d L, NNReal.mul_rpow,
      mul_left_comm, ← NNReal.rpow_add_of_nonneg L α.coe_nonneg
        (sub_nonneg.mpr (by exact_mod_cast ha)), add_sub_cancel, NNReal.rpow_one]
  rw [heq, one_mul, zero_mul, add_zero] at hh
  constructor
  · intro p hp
    refine (hn p hp).trans ?_
    rw [gain, add_mul]
    exact NNReal.coe_le_coe.mpr (le_add_right le_rfl)
  · apply hh.mono
    rw [gain, add_mul]
    exact le_add_left le_rfl

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
local notation "EU" => EuclideanSpace ℝ n
local notation "M" => Matrix n n ℝ

/-- On every sufficiently small space-time cylinder, freeze a parabolic
Lipschitz principal matrix at its initial centre. The same cost applies
to every shorter positive time interval, every positive definite matrix
field with this frozen value and Lipschitz bound, and every classical
zero-data solution. Lower jets and forcing are measured at exponent α. -/
public theorem small_cylinder_hessian (A : M) (hA : A.PosDef)
    (ha : 0 < α) (hl : α < 1) (L : ℝ≥0) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ≥0), ∀ (x : EU) (r : ℝ≥0), r < R →
    ∃ H : ℝ≥0, ∀ T : ℝ≥0, 0 < T → T ≤ R^2 → ∀ a : ℝ → EU → M,
      a 0 x = A → (∀ p ∈ cylinder x R T, (a p.time p.space).PosDef) →
      (∀ i j, LipschitzOnWith L (fun p : ParabolicPoint EU => a p.time p.space i j)
        (cylinder x R T)) →
      ∀ C : ℝ≥0, ∀ u f : ℝ → EU → ℝ,
      (∀ y ∈ Metric.closedBall x (R : ℝ), u 0 y = 0) →
      Controlled α C (cylinder x R T) (lower u) →
      Controlled α C (cylinder x R T) (fun p => f p.time p.space) →
      (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (u p.time) p.space ∧
        HasDerivWithinAt (fun t => u t p.space)
          (matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (u p.time)) p.space) +
            f p.time p.space) (Icc 0 T) p.time) →
      Controlled α (H * C) (cylinder x r T)
        (fun p => fderiv ℝ (fderiv ℝ (u p.time)) p.space) := by
  let k := fun R : ℝ≥0 => perturbationFactor A hA α (gain α (R^2) * L) 1
  have hlim : Tendsto k (𝓝 (0 : ℝ≥0)) (𝓝 0) := by
    have hsq : Tendsto (fun R : ℝ≥0 => R^2) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (α := ℝ≥0) (x := 𝓝 0)).pow 2
    have hd := ((gain_tendsto hl).comp hsq).mul_const L
    simpa only [k,perturbationFactor,Function.comp_apply,zero_mul,mul_zero] using
      (hd.const_mul (2 * (Fintype.card n : ℝ≥0)^2)).mul_const
        (spdHeatPotentialSchauderConst A hA α 1 1 1)
  have hk : ∀ᶠ R in 𝓝[>] (0 : ℝ≥0), k R < 1 :=
    (hlim.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hk,Ioo_mem_nhdsGT zero_lt_one] with R hR hR'
  intro x r hr
  obtain ⟨H,hH⟩ := interior_perturbed_hessian x A hA ha hl hr hR
  refine ⟨H,?_⟩
  intro T hT ht a hz hap hab
  refine hH T hT (ht.trans (pow_le_one₀ (by positivity) hR'.2.le)) a hap ?_
  intro i j
  simpa only [parabolicPoint_time,parabolicPoint_space,hz] using
    control_sub_center x hl.le ht (hab i j)

end KAWA.Cutoff
