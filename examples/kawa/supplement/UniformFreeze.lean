module

public import FreezeInteriorVector
import all FreezeInteriorVector
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.Instances.Matrix

/-!
# Uniform freezing over compact sets of positive definite matrices

Auxiliary estimates for Tosatti, KAWA, Theorem 3.11, p. 23.
Translation removes the dependence of the spatial cutoff cost on the
centre. We then cover a compact family of frozen coefficients by finitely
many strict perturbation neighborhoods. The argument uses only the
individual Schauder constants and does not assume their continuity.
-/

noncomputable section
namespace KAWA.Cutoff
open Set Filter Matrix KAWA.Perturbed
open scoped Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1024

variable {α C D R T r : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

private theorem shift_mem {y x z : E} (hy : y ∈ Metric.closedBall x (R : ℝ)) :
    y + z ∈ Metric.closedBall (x+z) (R : ℝ) := by
  simpa only [Metric.mem_closedBall,dist_add_right] using hy

private theorem shift_control {x : E} (z : E) {f : ParabolicPoint E → F}
    (hf : Controlled α C (cylinder (x+z) R T) f) :
    Controlled α C (cylinder x R T) (fun p => f (parabolicPoint p.time (p.space + z))) := by
  let c : cylinder x R T → cylinder (x+z) R T := fun p =>
    ⟨parabolicPoint p.val.time (p.val.space + z),p.property.1,shift_mem p.property.2⟩
  constructor
  · exact fun p hp => hf.1 _ (c ⟨p,hp⟩).property
  · intro p q
    refine hf.2.edist_le_of_le (x := c p) (y := c q) ?_
    change edist (parabolicPoint p.val.time (p.val.space + z))
      (parabolicPoint q.val.time (q.val.space + z)) ≤ edist p.val q.val
    rw [edist_dist, edist_dist, dist_parabolicPoint,dist_add_right]
    apply ENNReal.ofReal_le_ofReal
    simpa only [parabolicPoint_time_space] using
      (dist_parabolicPoint p.val.time q.val.time p.val.space q.val.space).ge

private theorem to_zero {x : E} {f : ParabolicPoint E → F}
    (hf : Controlled α C (cylinder x R T) f) :
    Controlled α C (cylinder 0 R T) (fun p => f (parabolicPoint p.time (p.space + x))) :=
  shift_control x (by rwa [zero_add])

private theorem from_zero {x : E} {f : ParabolicPoint E → F}
    (hf : Controlled α C (cylinder 0 R T) (fun p => f (parabolicPoint p.time (p.space + x)))) :
    Controlled α C (cylinder x R T) f := by
  have h := shift_control (x := x) (-x) (R := R) (T := T) (C := C) (α := α)
    (f := fun p => f (parabolicPoint p.time (p.space + x))) (by rwa [add_neg_cancel])
  simpa only [parabolicPoint_time,parabolicPoint_space,add_assoc,neg_add_cancel,add_zero,
    parabolicPoint_time_space] using h

private theorem shift_hessian [NormedSpace ℝ E] [NormedSpace ℝ F] (f : E → F) (x y : E) :
    fderiv ℝ (fderiv ℝ (fun z => f (z + x))) y = fderiv ℝ (fderiv ℝ f) (y + x) := by
  have he : fderiv ℝ (fun z => f (z + x)) = fun z => fderiv ℝ f (z+x) :=
    funext fun _ => fderiv_comp_add_right _
  rw [he,fderiv_comp_add_right]

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
local notation "EU" => EuclideanSpace ℝ n
local notation "M" => Matrix n n ℝ

private theorem scalar_center_uniform (A : M) (hA : A.PosDef)
    (ha : 0 < α) (hl : α < 1) (hr : r < R) (hk : perturbationFactor A hA α D 1 < 1) :
    ∃ H : ℝ≥0, ∀ x : EU, ∀ T : ℝ≥0, 0 < T → T ≤ 1 → ∀ a : ℝ → EU → M,
      (∀ p ∈ cylinder x R T, (a p.time p.space).PosDef) →
      (∀ i j, Controlled α D (cylinder x R T) (fun p => a p.time p.space i j - A i j)) →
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
  obtain ⟨H,hH⟩ := interior_perturbed_hessian (0 : EU) A hA ha hl hr hk
  refine ⟨H,?_⟩
  intro x T hT ht a hap hab C u f hz hu hf hd
  let b := fun t y => a t (y + x)
  let w := fun t y => u t (y + x)
  let g := fun t y => f t (y + x)
  have mem {y} (hy : y ∈ Metric.closedBall (0 : EU) (R : ℝ)) : y + x ∈ Metric.closedBall x (R : ℝ) := by
    simpa only [zero_add] using shift_mem (z := x) hy
  have sub {p} (hp : p ∈ cylinder (0 : EU) R T) :
      parabolicPoint p.time (p.space + x) ∈ cylinder x R T := ⟨hp.1,mem hp.2⟩
  have hw : Controlled α C (cylinder (0 : EU) R T) (fun p => lower w p) := by
    simpa only [w,lower,parabolicPoint_time,parabolicPoint_space,fderiv_comp_add_right] using
      to_zero hu
  have hb (i j : n) : Controlled α D (cylinder (0 : EU) R T)
      (fun p => b p.time p.space i j - A i j) := to_zero (hab i j)
  have h := hH T hT ht b (fun p hp => hap _ (sub hp)) hb C w g
    (fun y hy => hz _ (mem hy)) hw (to_zero hf)
  apply from_zero
  have h' : ∀ p ∈ cylinder (0 : EU) R T, ContDiffAt ℝ 2 (w p.time) p.space ∧
      HasDerivWithinAt (fun t => w t p.space)
        (matrixLap (b p.time p.space) (fderiv ℝ (fderiv ℝ (w p.time)) p.space) +
          g p.time p.space) (Icc 0 T) p.time := by
    intro p hp
    obtain ⟨hs,ht'⟩ := hd _ (sub hp)
    constructor
    · exact hs.comp p.space (contDiffAt_id.add contDiffAt_const)
    · dsimp only [w]
      rw [shift_hessian]
      exact ht'
  simpa only [parabolicPoint_time,parabolicPoint_space,w,shift_hessian] using h h'

/-- A fixed neighborhood of the reference matrix works for all spatial
centres, time lengths at most one and normed target spaces. -/
public theorem uniform_perturbed_hessian_vector (A : M) (hA : A.PosDef)
    (ha : 0 < α) (hl : α < 1) (hr : r < R) (hk : perturbationFactor A hA α D 1 < 1) :
    ∃ H : ℝ≥0, ∀ x : EU, ∀ T : ℝ≥0, 0 < T → T ≤ 1 → ∀ a : ℝ → EU → M,
      (∀ p ∈ cylinder x R T, (a p.time p.space).PosDef) →
      (∀ i j, Controlled α D (cylinder x R T) (fun p => a p.time p.space i j - A i j)) →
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
  obtain ⟨H,hH⟩ := scalar_center_uniform A hA ha hl hr hk
  refine ⟨H,?_⟩
  intro x T hT ht a hap hab W _ _ C u f hu₀ hu hf hd
  have hs (p) (hp : p ∈ cylinder x R T) := (hd p hp).1
  refine test_hessian (u := u) (fun p hp => hs p (cylinder_mono hr.le le_rfl hp)) ?_
  intro l hL
  refine hH x T hT ht a hap hab C (fun t => l ∘ u t) (fun t => l ∘ f t)
    (fun y hy => by simp [hu₀ y hy]) (test_lower l hL hu hs) ?_ ?_
  · have h (w : W) : ‖l w‖ ≤ ‖w‖ :=
      (l.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
    refine contract_control hf (fun _ _ => h _) ?_
    intro p hp q hq
    exact (map_sub l _ _) ▸ h (f p.time p.space - f q.time q.space)
  · intro p hp
    refine ⟨l.contDiff.contDiffAt.comp _ (hs p hp),?_⟩
    have he : matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (l ∘ u p.time)) p.space) =
        l (matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (u p.time)) p.space)) := by
      simp only [matrixLap,map_sum,map_smul,hess_test l (hs p hp)]
    rw [he,Function.comp_apply,← map_add]
    exact l.hasFDerivAt.comp_hasDerivWithinAt _ (hd p hp).2

end KAWA.Cutoff
