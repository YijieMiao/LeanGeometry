module

public import PerturbedHeat
import DifferentialGeometry.Analysis.Calculus.Retraction.Ball

/-!
# Local zero-initial solution by freezing and a parabolic change of scale

The coefficient and forcing are used only on a closed spatial ball and a
closed time interval of length equal to the square of its radius. There is
no prescribed datum on the lateral boundary. We retract from all of space
onto the ball before solving, and return to the original space and time.
-/

noncomputable section

namespace KAWA.LocalHeat

open Set Filter Matrix
open scoped Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Calculus
open KAWA.Perturbed

variable {n F : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {α r C D : ℝ≥0} (x₀ : EuclideanSpace ℝ n)
local notation "EU" => EuclideanSpace ℝ n
local notation "P" => parabolicCylinder (Icc (0 : ℝ) 1) (univ : Set EU)
local notation "Q" => parabolicCylinder (Icc (0 : ℝ) ((r : ℝ)^2)) (Metric.closedBall x₀ (r : ℝ))

private def atScale (r : ℝ≥0) (p : ParabolicPoint EU) : ParabolicPoint EU :=
  parabolicDilationAt r (parabolicPoint 0 x₀)
    (parabolicPoint p.time (ballRetraction 1 p.space))

omit [DecidableEq n] [Nonempty n] in
private theorem atScale_mem (p : ParabolicPoint EU) (hp : p ∈ P) :
    atScale x₀ r p ∈ Q := by
  simp only [atScale, parabolicDilationAt_time, parabolicDilationAt_space,
    parabolicPoint_time, parabolicPoint_space, parabolicCylinder, mem_ofPred_eq, zero_add]
  constructor
  · exact ⟨mul_nonneg (sq_nonneg _) hp.1.1,
      mul_le_of_le_one_right (sq_nonneg _) hp.1.2⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg r.coe_nonneg]
    exact mul_le_of_le_one_right r.coe_nonneg (ballRetraction_mem_closedBall zero_le_one _)

omit [DecidableEq n] [Nonempty n] in
private theorem atScale_lip :
    LipschitzWith r (fun p : P => (⟨atScale x₀ r p.val, atScale_mem x₀ _ p.property⟩ : Q)) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [Subtype.dist_eq, atScale, dist_parabolicDilationAt]
  apply mul_le_mul_of_nonneg_left _ r.coe_nonneg
  have he : dist p.val q.val = max (|p.val.time - q.val.time| ^ (1 / 2 : ℝ))
        (dist p.val.space q.val.space) := by
    simpa only [parabolicPoint_time_space] using
      dist_parabolicPoint p.val.time q.val.time p.val.space q.val.space
  rw [dist_parabolicPoint, he]
  apply max_le_max le_rfl
  simpa using (lipschitzWith_one_ballRetraction (X := EU) zero_le_one).dist_le_mul
    p.val.space q.val.space

omit [DecidableEq n] [Nonempty n] in
private theorem atScale_dist (p : ParabolicPoint EU) (hp : p ∈ P) :
    dist (atScale x₀ r p) (parabolicPoint 0 x₀) ≤ r := by
  have he : parabolicDilationAt r (parabolicPoint 0 x₀) (parabolicPoint 0 0) =
      parabolicPoint 0 x₀ := by simp [parabolicDilationAt, parabolicTranslation, parabolicDilation]
  unfold atScale
  conv_lhs => rhs; rw [← he]
  rw [dist_parabolicDilationAt, dist_parabolicPoint, sub_zero, abs_of_nonneg hp.1.1,
    dist_zero_right]
  exact mul_le_of_le_one_right r.coe_nonneg (max_le
    (Real.rpow_le_one hp.1.1 hp.1.2 (by norm_num)) (ballRetraction_mem_closedBall zero_le_one _))

omit [DecidableEq n] [Nonempty n] in
private theorem scaled_holder {Y : Type*} [MetricSpace Y] (f : ParabolicPoint EU → Y)
    (hf : HolderWith C α ((Q).domRestrict f)) :
    HolderWith (C * r ^ (α : ℝ)) α ((P).domRestrict fun p => f (atScale x₀ r p)) := by
  simpa only [mul_one] using! hf.comp (atScale_lip x₀ (r := r)).holderWith

variable (a : ℝ → EuclideanSpace ℝ n → Matrix n n ℝ)
    (hA : (a 0 x₀).PosDef)
    (f : ℝ → EuclideanSpace ℝ n → F)
    (ha : 0 < α) (ha' : α < 1) (hr : 0 < r) (hr' : r ≤ 1)

local notation "δ" => (D * r ^ (α : ℝ) : ℝ≥0)
local notation "cst" =>
  (C * r^2 / (1 - perturbationFactor (a 0 x₀) hA α δ 1) *
    spdHeatPotentialSchauderConst (a 0 x₀) hA α 1 1 1 : ℝ≥0)

include ha ha' hr' in
private theorem scaled_solve
    (hcoef : ∀ i j, HolderWith D α ((Q).domRestrict fun p => a p.time p.space i j))
    (hk : perturbationFactor (a 0 x₀) hA α δ 1 < 1)
    (hfn : ∀ p ∈ Q, ‖f p.time p.space‖ ≤ C)
    (hfh : HolderWith C α ((Q).domRestrict fun p => f p.time p.space)) :
    ∃ v : ℝ → EU → F, v 0 = 0 ∧ IsParabolicC2On P v ∧
      (∀ p ∈ P, let q := atScale x₀ r p
        HasDerivAt (fun t => v t p.space)
          (matrixLap (a q.time q.space) (fderiv ℝ (fderiv ℝ (v p.time)) p.space)
            + (r : ℝ)^2 • f q.time q.space) p.time) ∧
      eParabolicC2HolderGaugeOn α P v ≤ ↑cst := by
  let A := a 0 x₀
  let b := fun t x =>
    let q := atScale x₀ r (parabolicPoint t x)
    a q.time q.space - A
  let g := fun t x =>
    let q := atScale x₀ r (parabolicPoint t x)
    (r : ℝ)^2 • f q.time q.space
  have hbn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x i j, ‖b t x i j‖ ≤ δ := by
    intro t ht x i j
    let p := parabolicPoint t x
    have hp : p ∈ P := ⟨ht, mem_univ _⟩
    have h0 : parabolicPoint 0 x₀ ∈ Q :=
      ⟨⟨le_rfl, sq_nonneg _⟩, Metric.mem_closedBall_self r.coe_nonneg⟩
    have hi := (hcoef i j).dist_le_of_le (x := ⟨_, atScale_mem x₀ p hp⟩)
      (y := ⟨_, h0⟩) (atScale_dist x₀ p hp)
    rw [dist_eq_norm] at hi
    rw [NNReal.coe_mul, NNReal.coe_rpow]
    exact hi
  have hbh (i j : n) : HolderWith δ α ((P).domRestrict fun p => b p.time p.space i j) := by
    intro p q
    simp only [domRestrict_apply, b, parabolicPoint_time_space, Matrix.sub_apply, edist_sub_right]
    exact scaled_holder x₀ _ (hcoef i j) p q
  have hgn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖g t x‖ ≤ (C * r^2 : ℝ≥0) := by
    intro t ht x
    simp only [g, norm_smul, Real.norm_of_nonneg (sq_nonneg _), NNReal.coe_mul, NNReal.coe_pow]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hfn _ (atScale_mem x₀ (parabolicPoint t x)
      ⟨ht, mem_univ _⟩)) (sq_nonneg _)
  have hgh : HolderWith (C * r^2) α ((P).domRestrict fun p => g p.time p.space) := by
    have he : C * r ^ (α : ℝ) * ‖(r : ℝ)^2‖₊ ≤ C * r^2 := by
      rw [nnNorm_pow, NNReal.nnNorm_eq]
      exact mul_le_mul_left (mul_le_of_le_one_right (by positivity)
        (NNReal.rpow_le_one hr' α.coe_nonneg)) _
    have hs := (scaled_holder x₀ _ hfh).smul ((r : ℝ)^2)
    intro p q
    simp only [domRestrict_apply, g, parabolicPoint_time_space]
    refine (hs p q).trans ?_
    gcongr
  obtain ⟨v, h0, _, hv, hp, he⟩ :=
    exists_perturbed_heat_closed A hA ha ha' zero_lt_one b hbn hbh hk g hgn hgh
  refine ⟨v, h0, hv, ?_, he⟩
  intro p h
  simpa only [b, g, parabolicPoint_time_space, add_sub_cancel] using hp p.time h.1 p.space

private def centre (r : ℝ≥0) : ParabolicPoint EU :=
  parabolicInverseDilationAt r (parabolicPoint 0 x₀) (parabolicPoint 0 0)

omit [DecidableEq n] [Nonempty n] in
include hr in
private theorem inverse_data (p : ParabolicPoint EU) (hp : p ∈ Q) :
    parabolicDilationAt r⁻¹ (centre x₀ r) p ∈ P ∧
    atScale x₀ r (parabolicDilationAt r⁻¹ (centre x₀ r) p) = p := by
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hr
  have hnorm : ‖(r : ℝ)⁻¹ • (p.space - x₀)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hr0, mul_one]
    rw [← dist_eq_norm]
    exact hp.2
  rw [centre, parabolicDilationAt_inverse_eq_inverseDilationAt r hr]
  constructor
  · refine ⟨?_, mem_univ _⟩
    simp only [parabolicInverseDilationAt_time, parabolicPoint_time, sub_zero]
    exact ⟨div_nonneg hp.1.1 (sq_nonneg _), (div_le_one (by positivity)).mpr hp.1.2⟩
  · unfold atScale
    have h1 : ‖(parabolicInverseDilationAt r (parabolicPoint 0 x₀) p).space‖ ≤ 1 := hnorm
    rw [ballRetraction_eq_self_of_mem h1, parabolicPoint_time_space,
      parabolicDilationAt_inverseDilationAt r hr]

omit [DecidableEq n] [Nonempty n] [CompleteSpace F] in
private theorem matrix_smul (B : Matrix n n ℝ) (H : EU →L[ℝ] EU →L[ℝ] F) (c : ℝ) :
    matrixLap B (c • H) = c • matrixLap B H := by
  simp only [matrixLap, Finset.smul_sum, smul_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    smul_comm (B i j) c _

omit [DecidableEq n] [Nonempty n] [CompleteSpace F] in
include hr in
private theorem inverse_pde (v : ℝ → EU → F)
    (hv : ∀ p ∈ P, ContDiff ℝ 2 (v p.time))
    (hpde : ∀ p ∈ P, let q := atScale x₀ r p
      HasDerivAt (fun t => v t p.space)
        (matrixLap (a q.time q.space) (fderiv ℝ (fderiv ℝ (v p.time)) p.space)
          + (r : ℝ)^2 • f q.time q.space) p.time)
    (p : ParabolicPoint EU) (hp : p ∈ Q) :
    let u := parabolicRescaleAt r⁻¹ (centre x₀ r) v
    HasDerivAt (fun t => u t p.space)
      (matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (u p.time)) p.space)
        + f p.time p.space) p.time := by
  let c := centre x₀ r
  let q := parabolicDilationAt r⁻¹ c p
  let u := parabolicRescaleAt r⁻¹ c v
  obtain ⟨hq, heq⟩ := inverse_data x₀ hr p hp
  have hj : fderiv ℝ (fderiv ℝ (u p.time)) p.space =
      ((r⁻¹ : ℝ≥0) : ℝ)^2 • fderiv ℝ (fderiv ℝ (v q.time)) q.space := by
    rw [← hessianCurryEquiv_iteratedFDeriv_two_eq_fderiv,
      ← hessianCurryEquiv_iteratedFDeriv_two_eq_fderiv]
    change hessianCurryEquiv EU F (parabolicSpatialJet 2 u p) =
      _ • hessianCurryEquiv EU F (parabolicSpatialJet 2 v q)
    rw [show parabolicSpatialJet 2 u p =
      ((r⁻¹ : ℝ≥0) : ℝ)^2 • parabolicSpatialJet 2 v q from
        parabolicSpatialJet_rescaleAt _ _ _ _ _ (hv _ hq), map_smul]
  have h := hpde q hq
  dsimp only at h
  have he : atScale x₀ r q = p := heq
  rw [he] at h
  have ht : HasDerivAt (fun t : ℝ => c.time + ((r⁻¹ : ℝ≥0) : ℝ)^2 * t)
      (((r⁻¹ : ℝ≥0) : ℝ)^2) p.time := by
    simpa only [mul_one] using! (((hasDerivAt_id' p.time).const_mul (((r⁻¹ : ℝ≥0) : ℝ)^2)).const_add c.time)
  have hd := h.scomp p.time ht
  have hs : ((r⁻¹ : ℝ≥0) : ℝ)^2 * (r : ℝ)^2 = 1 := by
    rw [NNReal.coe_inv, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  rw [smul_add, smul_smul, hs, one_smul] at hd
  dsimp only
  rw [hj, matrix_smul]
  exact hd

include ha ha' hr hr' in
/-- Local zero-initial solvability on a ball for a variable principal
matrix, positive definite at the centre of the initial face. The smallness
condition involves the original Hölder constant times the radius to the
Hölder exponent. The equation and gauge use original coordinates. This is
a local right inverse without any lateral boundary condition. -/
public theorem exists_local_heat_closed
    (hcoef : ∀ i j, HolderWith D α ((Q).domRestrict fun p => a p.time p.space i j))
    (hk : perturbationFactor (a 0 x₀) hA α δ 1 < 1)
    (hfn : ∀ p ∈ Q, ‖f p.time p.space‖ ≤ C)
    (hfh : HolderWith C α ((Q).domRestrict fun p => f p.time p.space)) :
    ∃ u : ℝ → EU → F, u 0 = 0 ∧ IsParabolicC2On Q u ∧
      (∀ t ∈ Icc 0 ((r : ℝ)^2), ∀ x ∈ Metric.closedBall x₀ (r : ℝ),
        HasDerivAt (fun s => u s x)
          (matrixLap (a t x) (fderiv ℝ (fderiv ℝ (u t)) x) + f t x) t) ∧
      eParabolicC2HolderGaugeOn α Q u ≤ parabolicC2HolderRescaleConst r⁻¹ α cst := by
  obtain ⟨v, h0, hv, hpde, he⟩ :=
    scaled_solve x₀ a hA f ha ha' hr' hcoef hk hfn hfh
  have hs : ∀ p ∈ P, ContDiff ℝ 2 (v p.time) := by
    intro p hp
    apply contDiff_iff_contDiffAt.mpr
    exact fun x => hv.1 (parabolicPoint p.time x) ⟨hp.1, mem_univ _⟩
  let u := parabolicRescaleAt r⁻¹ (centre x₀ r) v
  have hd := inverse_pde x₀ a f hr v hs hpde
  refine ⟨u, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · funext x
    simp [u, centre, h0]
  · intro p hp
    exact (contDiff_parabolicRescaleAt_space r⁻¹ (centre x₀ r) v p.time
      (hs _ (inverse_data x₀ hr p hp).1)).contDiffAt
  · exact fun p hp => (hd p hp).differentiableAt
  · exact fun t ht x hx => hd (parabolicPoint t x) ⟨ht, hx⟩
  · exact (eParabolicC2HolderGaugeOn_mono
      (fun p hp => (inverse_data x₀ hr p hp).1) α u).trans
      (eParabolicC2HolderGaugeOn_rescaleAt_le r⁻¹ α _ (centre x₀ r) P v hs he)

include hA ha ha' hr in
/-- Every parabolically Hölder principal matrix positive definite at the
base point has a local inverse for zero initial data. The admissible
radius is chosen before the forcing and its bound. No smallness assumption
is imposed on the coefficient Hölder constant. -/
public theorem exists_local_heat_radius
    (hcoef : ∀ i j, HolderWith D α ((Q).domRestrict fun p => a p.time p.space i j)) :
    ∃ s : ℝ≥0, 0 < s ∧ s ≤ r ∧ ∃ M : ℝ≥0,
    ∀ (C : ℝ≥0) (g : ℝ → EU → F),
      (∀ p ∈ parabolicCylinder (Icc (0 : ℝ) ((s : ℝ)^2)) (Metric.closedBall x₀ (s : ℝ)),
        ‖g p.time p.space‖ ≤ C) →
      HolderWith C α ((parabolicCylinder (Icc (0 : ℝ) ((s : ℝ)^2))
        (Metric.closedBall x₀ (s : ℝ))).domRestrict fun p => g p.time p.space) →
      ∃ u : ℝ → EU → F, u 0 = 0 ∧
        IsParabolicC2On (parabolicCylinder (Icc 0 ((s : ℝ)^2))
          (Metric.closedBall x₀ (s : ℝ))) u ∧
        (∀ t ∈ Icc 0 ((s : ℝ)^2), ∀ x ∈ Metric.closedBall x₀ (s : ℝ),
          HasDerivAt (fun z => u z x)
            (matrixLap (a t x) (fderiv ℝ (fderiv ℝ (u t)) x) + g t x) t) ∧
        eParabolicC2HolderGaugeOn α (parabolicCylinder (Icc 0 ((s : ℝ)^2))
          (Metric.closedBall x₀ (s : ℝ))) u ≤ ↑(M*C) := by
  let k := fun s : ℝ≥0 => perturbationFactor (a 0 x₀) hA α (D * s ^ (α : ℝ)) 1
  have hcont : Continuous k := by
    unfold k perturbationFactor
    exact (continuous_const.mul (continuous_const.mul
      (NNReal.continuous_rpow_const α.coe_nonneg))).mul continuous_const
  have hk0 : k 0 < 1 := by
    have h : (α : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    simp [k, perturbationFactor, NNReal.zero_rpow h]
  have hs : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), k s < 1 :=
    (hcont.continuousWithinAt.tendsto).eventually (gt_mem_nhds hk0)
  obtain ⟨s, hs', hs1⟩ := (hs.and (Ioo_mem_nhdsGT (lt_min hr zero_lt_one))).exists
  have hsr := hs1.2.trans_le (min_le_left _ _)
  have hsu := hs1.2.trans_le (min_le_right _ _)
  have hsub : parabolicCylinder (Icc 0 ((s : ℝ)^2)) (Metric.closedBall x₀ (s : ℝ)) ⊆ Q := by
    intro p hp
    exact ⟨⟨hp.1.1, hp.1.2.trans (by gcongr)⟩,
      Metric.closedBall_subset_closedBall (by exact_mod_cast hsr.le) hp.2⟩
  let B := s^2 / (1 - k s) * spdHeatPotentialSchauderConst (a 0 x₀) hA α 1 1 1
  refine ⟨s, hs1.1, hsr.le, parabolicC2HolderRescaleConst s⁻¹ α B, ?_⟩
  intro L g hm hg
  have hh := fun i j => ((HolderWith.restrict_iff.mp (hcoef i j)).mono hsub).holderWith
  obtain ⟨u, h0, hu, hp, he⟩ :=
    exists_local_heat_closed x₀ a hA g ha ha' hs1.1 hsu.le hh hs' hm hg
  refine ⟨u, h0, hu, hp, ?_⟩
  have eq : parabolicC2HolderRescaleConst s⁻¹ α
      (L * s^2 / (1 - k s) * spdHeatPotentialSchauderConst (a 0 x₀) hA α 1 1 1) =
        parabolicC2HolderRescaleConst s⁻¹ α B * L := by
    unfold parabolicC2HolderRescaleConst B
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  rw [← eq]
  exact he

end KAWA.LocalHeat
