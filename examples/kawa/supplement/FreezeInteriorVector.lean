module

public import FreezeInteriorRadius
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Interior Schauder estimate for a common principal matrix

Apply the scalar comparison theorem to every contractive real functional.
Hahn–Banach recovers the operator norm of the full vector-valued Hessian
and of each of its increments. This permits a matrix-valued unknown in
the chart metric equation without a factor counting its components.
-/

noncomputable section
namespace KAWA.Cutoff
open Set Filter Matrix
open scoped Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

variable {α C : ℝ≥0} {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  {S : Set (ParabolicPoint E)}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem contract_control {u : ParabolicPoint E → F} {v : ParabolicPoint E → G}
    (hu : Controlled α C S u)
    (hn : ∀ p ∈ S, ‖v p‖ ≤ ‖u p‖)
    (hd : ∀ p ∈ S, ∀ q ∈ S, ‖v p - v q‖ ≤ ‖u p - u q‖) :
    Controlled α C S v := by
  refine ⟨fun p hp => (hn p hp).trans (hu.1 p hp),?_⟩
  intro p q
  refine le_trans ?_ (hu.2 p q)
  rw [edist_dist,edist_dist,dist_eq_norm,dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (hd _ p.property _ q.property)

private theorem test_lower (l : F →L[ℝ] ℝ) (hl : ‖l‖ ≤ 1)
    {u : ℝ → E → F} (hu : Controlled α C S (lower u))
    (hs : ∀ p ∈ S, ContDiffAt ℝ 2 (u p.time) p.space) :
    Controlled α C S (lower (fun t => l ∘ u t)) := by
  let act := fun z : F × (E →L[ℝ] F) => (l z.1,l.comp z.2)
  have bound (z) : ‖act z‖ ≤ ‖z‖ := by
    rw [Prod.norm_def,Prod.norm_def]
    exact max_le_max ((l.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hl))
      ((l.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hl))
  have eq (p) (hp : p ∈ S) : lower (fun t => l ∘ u t) p = act (lower u p) := by
    exact Prod.ext rfl (l.hasFDerivAt.comp p.space
      ((hs p hp).differentiableAt two_ne_zero).hasFDerivAt).fderiv
  refine contract_control hu (fun p hp => by rw [eq p hp]; exact bound _) ?_
  intro p hp q hq
  rw [eq p hp,eq q hq]
  have he : act (lower u p) - act (lower u q) = act (lower u p - lower u q) := by
    ext <;> simp [act]
  rw [he]
  exact bound _

private theorem hess_dual_norm {H : E →L[ℝ] E →L[ℝ] F} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ l : F →L[ℝ] ℝ, ‖l‖ ≤ 1 →
      ∃ G : E →L[ℝ] E →L[ℝ] ℝ, ‖G‖ ≤ B ∧ ∀ y z, G y z = l (H y z)) :
    ‖H‖ ≤ B := by
  refine H.opNorm_le_bound hB fun y => (H y).opNorm_le_bound (by positivity) fun z => ?_
  obtain ⟨l,hl,he⟩ := exists_dual_vector'' ℝ (H y z)
  change l (H y z) = ‖H y z‖ at he
  obtain ⟨G,hg,hG⟩ := h l hl
  rw [← he,← hG y z]
  exact (le_abs_self _).trans (((G y).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((G.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hg (norm_nonneg _))) (norm_nonneg _)))

private theorem hess_test (l : F →L[ℝ] ℝ) {u : E → F} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (y z : E) :
    fderiv ℝ (fderiv ℝ (l ∘ u)) x y z = l (fderiv ℝ (fderiv ℝ u) x y z) := by
  have he := congrArg (fun B : E [×2]→L[ℝ] ℝ => B ![y,z])
    (l.iteratedFDeriv_comp_left (i := 2) hu le_rfl)
  simpa [iteratedFDeriv_two_apply] using he

private theorem test_hessian {u : ℝ → E → F}
    (hs : ∀ p ∈ S, ContDiffAt ℝ 2 (u p.time) p.space)
    (hd : ∀ l : F →L[ℝ] ℝ, ‖l‖ ≤ 1 → Controlled α C S
      (fun p => fderiv ℝ (fderiv ℝ (l ∘ u p.time)) p.space)) :
    Controlled α C S (fun p => fderiv ℝ (fderiv ℝ (u p.time)) p.space) := by
  let H := fun (p : ParabolicPoint E) => fderiv ℝ (fderiv ℝ (u p.time)) p.space
  let G := fun (l : F →L[ℝ] ℝ) (p : ParabolicPoint E) =>
    fderiv ℝ (fderiv ℝ (l ∘ u p.time)) p.space
  constructor
  · intro p hp
    exact hess_dual_norm C.coe_nonneg fun l hl => ⟨G l p,(hd l hl).1 p hp,hess_test l (hs p hp)⟩
  · intro p q
    have h : ‖H p - H q‖ ≤ C * dist p q ^ (α : ℝ) := by
      apply hess_dual_norm (by positivity)
      intro l hl
      refine ⟨G l p - G l q,?_,?_⟩
      · rw [← dist_eq_norm]
        exact (hd l hl).2.dist_le p q
      · intro y z
        simp only [H,G,sub_apply,map_sub,hess_test l (hs _ p.property),
          hess_test l (hs _ q.property)]
    rw [edist_dist,edist_dist,dist_eq_norm]
    have he := ENNReal.ofReal_le_ofReal h
    rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg] at he

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
local notation "EU" => EuclideanSpace ℝ n
local notation "M" => Matrix n n ℝ

/-- Full interior Hessian estimate for a vector-valued equation with a
common principal matrix. The constant is chosen before the target space. -/
public theorem small_cylinder_hessian_vector (A : M) (hA : A.PosDef)
    (ha : 0 < α) (hl : α < 1) (L : ℝ≥0) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ≥0), ∀ (x : EU) (r : ℝ≥0), r < R →
    ∃ H : ℝ≥0, ∀ T : ℝ≥0, 0 < T → T ≤ R^2 → ∀ a : ℝ → EU → M,
      a 0 x = A → (∀ p ∈ cylinder x R T, (a p.time p.space).PosDef) →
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
  filter_upwards [small_cylinder_hessian A hA ha hl L] with R hR
  intro x r hr
  obtain ⟨H,hH⟩ := hR x r hr
  refine ⟨H,?_⟩
  intro T hT ht a hz hap hab W _ _ C u f hu₀ hu hf hd
  have hs (p) (hp : p ∈ cylinder x R T) := (hd p hp).1
  refine test_hessian (u := u) (fun p hp => hs p (cylinder_mono hr.le le_rfl hp)) ?_
  intro l hL
  refine hH T hT ht a hz hap hab C (fun t => l ∘ u t) (fun t => l ∘ f t)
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
