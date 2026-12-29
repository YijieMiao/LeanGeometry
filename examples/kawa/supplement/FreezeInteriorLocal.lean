module

public import FreezeInterior
import all TruncateHeat
import all JetGlobal
import all CutoffError
import DifferentialGeometry.Analysis.Calculus.Retraction.Ball
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Ring

/-!
# Interior estimates with a variable principal matrix

The principal coefficients are continued by radial retraction. The source
after multiplication by a cutoff uses only the original source, the value
and the gradient. Its bound is uniform in the solution, the coefficient
field within a fixed Hölder neighborhood, and the length of the time slab.
The time derivative can be one-sided at either time face.
-/

noncomputable section
namespace KAWA.Cutoff
open Set Filter Matrix
open scoped Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Calculus
open KAWA.Perturbed

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {n : Type*} [Fintype n] {α T R r C D : ℝ≥0}
local notation "EU" => EuclideanSpace ℝ n
local notation "Q" => parabolicCylinder (Icc (0 : ℝ) T) (univ : Set EU)
local notation "M" => Matrix n n ℝ

private def retract (x : EU) (R : ℝ≥0) (y : EU) := x + ballRetraction (R : ℝ) (y - x)

private theorem retract_mem (x y : EU) :
    retract x R y ∈ Metric.closedBall x (R : ℝ) := by
  rw [Metric.mem_closedBall, dist_eq_norm, retract, add_sub_cancel_left]
  exact ballRetraction_mem_closedBall R.coe_nonneg _

private theorem retract_eq {x y : EU} (h : y ∈ Metric.closedBall x (R : ℝ)) :
    retract x R y = y := by
  rw [Metric.mem_closedBall, dist_eq_norm] at h
  rw [retract,ballRetraction_eq_self_of_mem h,add_sub_cancel]

private theorem control_retract {x : EU} {g : ℝ → EU → ℝ}
    (hg : Controlled α D (cylinder x R T) (fun p => g p.time p.space)) :
    Controlled α D Q (fun p => g p.time (retract x R p.space)) := by
  let c : Q → cylinder x R T := fun p =>
    ⟨parabolicPoint p.val.time (retract x R p.val.space), p.property.1, retract_mem _ _⟩
  constructor
  · exact fun p hp => hg.1 _ (c ⟨p,hp⟩).property
  · intro p q
    refine hg.2.edist_le_of_le (x := c p) (y := c q) ?_
    change edist (parabolicPoint p.val.time (retract x R p.val.space))
      (parabolicPoint q.val.time (retract x R q.val.space)) ≤ edist p.val q.val
    rw [edist_dist, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have hpq : dist p.val q.val = max (|p.val.time - q.val.time| ^ (1 / 2 : ℝ))
        (dist p.val.space q.val.space) := by
      simpa only [parabolicPoint_time_space] using
        dist_parabolicPoint p.val.time q.val.time p.val.space q.val.space
    rw [dist_parabolicPoint, hpq]
    refine max_le_max le_rfl ?_
    simpa [retract] using (lipschitzWith_one_ballRetraction (X := EU) R.coe_nonneg).dist_le_mul
      (p.val.space - x) (q.val.space - x)

private theorem quant_sum {ι E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (s : Finset ι) {S : Set (ParabolicPoint E)} {f : ι → ParabolicPoint E → F} {L : ι → ℝ≥0}
    (hf : ∀ i, Controlled α (L i) S (f i)) :
    Controlled α (∑ i ∈ s, L i) S (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ _ => by simp, HolderWith.zero⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨fun p hp => (norm_add_le _ _).trans (add_le_add ((hf i).1 p hp) (ih.1 p hp)),
      (hf i).2.add ih.2⟩

private theorem uniform_commutator (x₀ : EU) (A : M) (R D : ℝ≥0)
    {χ : EU → ℝ} (hc : ContDiff ℝ 3 χ) (ha : α ≤ 1) :
    ∃ B : ℝ≥0, ∀ T : ℝ≥0, T ≤ 1 → ∀ a : ℝ → EU → M,
      (∀ i j, Controlled α D (cylinder x₀ R T) (fun p => a p.time p.space i j - A i j)) →
      Controlled α B (cylinder x₀ R T) (cutoffCoefficient a χ) := by
  let e := EuclideanSpace.basisFun n ℝ
  let value := ContinuousLinearMap.fst ℝ ℝ (EU →L[ℝ] ℝ)
  let grad := fun i => (ContinuousLinearMap.apply ℝ ℝ (e i)).comp
    (ContinuousLinearMap.snd ℝ ℝ (EU →L[ℝ] ℝ))
  let H := fun i j (z : EU) =>
    fderiv ℝ (fderiv ℝ χ) z (e i) (e j) • value +
      fderiv ℝ χ z (e i) • grad j + fderiv ℝ χ z (e j) • grad i
  have smooth (i j : n) : ContDiff ℝ 1 (H i j) := by
    have h₁ := hc.fderiv_right (m := 2) (by norm_num)
    have h₂ := h₁.fderiv_right (m := 1) (by norm_num)
    have h₃ := h₁.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    exact ((((h₂.clm_apply contDiff_const).clm_apply contDiff_const).smul contDiff_const).add
      ((h₃.clm_apply contDiff_const).smul contDiff_const)).add
      ((h₃.clm_apply contDiff_const).smul contDiff_const)
  choose L hL using fun i j => of_spatial (x := x₀) (R := R) (T := 1) ha (smooth i j)
  let eF := ContinuousLinearMap.lsmul ℝ ℝ (E := (ℝ × (EU →L[ℝ] ℝ)) →L[ℝ] ℝ)
  let B := fun i j => 2 * (2 * ‖eF‖₊ * (D + ‖A i j‖₊)) * L i j
  refine ⟨∑ i, ∑ j, B i j,?_⟩
  intro T hT a hb
  have hentry (i j : n) : Controlled α (B i j) (cylinder x₀ R T)
      (fun p => a p.time p.space i j • H i j p.space) := by
    have h : Controlled α (D + ‖A i j‖₊) (cylinder x₀ R T) (fun p => a p.time p.space i j) := by
      constructor
      · intro p hp
        have he : a p.time p.space i j = (a p.time p.space i j - A i j) + A i j := by abel
        dsimp only
        rw [he]
        exact (norm_add_le _ _).trans (add_le_add ((hb i j).1 p hp) le_rfl)
      · have hc' : HolderWith D α ((cylinder x₀ R T).domRestrict fun p => a p.time p.space i j) := by
          intro p q
          simpa only [Set.domRestrict_apply, edist_sub_right] using (hb i j).2 p q
        exact hc'.mono (le_add_right le_rfl)
    have heF : Controlled α ‖eF‖₊ (cylinder x₀ R T) (fun _ => eF) :=
      ⟨fun _ _ => le_rfl,HolderWith.const⟩
    exact (heF.apply h).apply ((hL i j).mono (cylinder_mono le_rfl hT) le_rfl)
  exact quant_sum Finset.univ (fun i => quant_sum Finset.univ (hentry i))

private theorem time_cutoff {v : ℝ → EU → ℝ} {χ : EU → ℝ} {p : ParabolicPoint EU} {g : ℝ}
    (a : ℝ → EU → M) (hc : ContDiffAt ℝ 2 χ p.space)
    (hv : ContDiffAt ℝ 2 (v p.time) p.space)
    (hp : HasDerivWithinAt (fun t => v t p.space)
      (matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (v p.time)) p.space) + g)
        (Icc 0 T) p.time) :
    HasDerivWithinAt (fun t => χ p.space * v t p.space)
      (matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (χ * v p.time)) p.space) +
        (χ p.space * g - cutoffCoefficient a χ p (lower v p))) (Icc 0 T) p.time := by
  have h : matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (χ * v p.time)) p.space) =
      χ p.space * matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (v p.time)) p.space) +
        cutoffCoefficient a χ p (lower v p) := by
    unfold matrixLap cutoffCoefficient
    simp only [lower, sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [product_hessian hc hv]
    ring
  rw [h]
  convert hp.const_mul (χ p.space) using 1
  ring

private theorem coefficient_zero {χ : EU → ℝ} {p : ParabolicPoint EU}
    (a : ℝ → EU → M) (hc : χ =ᶠ[𝓝 p.space] 0) : cutoffCoefficient a χ p = 0 := by
  have he := (hc.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  simp [cutoffCoefficient,he,hc.fderiv_eq (𝕜 := ℝ)]

variable [DecidableEq n] [Nonempty n]

/-- Uniform interior estimate for the full real Hessian. Both time faces
are included. The initial condition is local and no lateral data are
required. Only the lower jets and the forcing have a prescribed bound. -/
public theorem interior_perturbed_hessian (x : EU) (A : M) (hA : A.PosDef)
    (ha : 0 < α) (hl : α < 1) (hr : r < R) (hk : perturbationFactor A hA α D 1 < 1) :
    ∃ H : ℝ≥0, ∀ T : ℝ≥0, 0 < T → T ≤ 1 → ∀ a : ℝ → EU → M,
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
  obtain ⟨d,hrd,hd⟩ := exists_between hr
  obtain ⟨b,hdb,hb⟩ := exists_between hd
  let χ : ContDiffBump x := ⟨d,b,lt_of_le_of_lt r.coe_nonneg hrd,hdb⟩
  obtain ⟨P,hP⟩ := of_spatial (T := 1) (x := x) (R := R) hl.le (g := χ) χ.contDiff
  obtain ⟨J,hJ⟩ := uniform_commutator x A R D (χ := χ) χ.contDiff hl.le
  have buffer : ∀ z ∈ Metric.closedBall x (b : ℝ), ∀ y ∈ (univ : Set EU),
      dist y z ≤ (R : ℝ) - b → y ∈ Metric.closedBall x (R : ℝ) := by
    intro z hz y _ hy
    exact Metric.mem_closedBall.mpr ((dist_triangle y z x).trans
      ((add_le_add hy (Metric.mem_closedBall.mp hz)).trans_eq (sub_add_cancel _ _)))
  obtain ⟨B,hB⟩ := extend_control (F := ℝ) (sub_pos.mpr (show (b : ℝ) < R from hb)) buffer α
  let V := 2 * (2 * ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖₊ * P)
  let G := V + 2 * J
  let K := spdHeatPotentialSchauderConst A hA α 1 1 1
  let F := 1 - perturbationFactor A hA α D 1
  refine ⟨B * G / F * K,?_⟩
  intro T hT ht a hap hab C u f hz hu hf hpde
  let S := parabolicCylinder (Icc (0 : ℝ) T) (univ : Set EU)
  let v := fun t => (χ : EU → ℝ) * u t
  let g := fun t y => χ y * f t y -
    cutoffCoefficient a χ (parabolicPoint t y) (lower u (parabolicPoint t y))
  let a' := fun t y => a t (retract x R y)
  have off (y : EU) (hy : y ∉ Metric.closedBall x (b : ℝ)) :
      (χ : EU → ℝ) =ᶠ[𝓝 y] 0 := by
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz'
    have hlt : (b : ℝ) < dist z x := lt_of_not_ge (fun h => hz' (Metric.mem_closedBall.mpr h))
    exact χ.zero_of_le_dist hlt.le
  have hoff (t : ℝ) (y : EU) (hy : y ∉ Metric.closedBall x (b : ℝ)) :
      v t =ᶠ[𝓝 y] 0 := by
    filter_upwards [off y hy] with z hz'
    change χ z * u t z = 0
    rw [hz',Pi.zero_apply,zero_mul]
  have goff (t : ℝ) (y : EU) (hy : y ∉ Metric.closedBall x (b : ℝ)) : g t y = 0 := by
    have he : χ y = 0 := (off _ hy).self_of_nhds
    simp [g,he,coefficient_zero (p := parabolicPoint t y) a (off _ hy)]
  have hz' : v 0 = 0 := by
    funext y
    by_cases h : y ∈ Metric.closedBall x (b : ℝ)
    · change χ y * u 0 y = 0
      rw [hz _ (Metric.closedBall_subset_closedBall (show (b : ℝ) ≤ R from hb.le) h),mul_zero]
    · exact (hoff _ _ h).self_of_nhds
  have hp := hP.mono (cylinder_mono le_rfl ht) le_rfl
  have hv : Controlled α (B * (V * C)) S (fun p => v p.time p.space) := by
    have hw : Controlled α C (cylinder x R T) (fun p => u p.time p.space) := by
      constructor
      · intro p h
        exact (norm_fst_le (lower u p)).trans (hu.1 _ h)
      · intro p q
        exact (le_max_left _ _).trans (hu.2 p q)
    exact hB T _ _ (control_mul hp hw) (fun p _ h => (hoff _ _ h).self_of_nhds)
  have hg : Controlled α (B * (G * C)) S (fun p => g p.time p.space) := by
    have hc : Controlled α (V * C + 2 * J * C) (cylinder x R T)
        (fun p => g p.time p.space) :=
      control_difference (control_mul hp hf) ((hJ T ht a hab).apply hu) (fun p _ => rfl)
    rw [← add_mul] at hc
    exact hB T _ _ hc (fun p _ h => goff _ _ h)
  have hj (t : ℝ) (h : t ∈ Icc 0 (T : ℝ)) (y : EU) :
      ContDiffAt ℝ 2 (v t) y ∧ HasDerivWithinAt (fun s => v s y)
        (matrixLap (a' t y) (fderiv ℝ (fderiv ℝ (v t)) y) + g t y) (Icc 0 T) t := by
    by_cases hy : y ∈ Metric.closedBall x (b : ℝ)
    · have he := Metric.closedBall_subset_closedBall (show (b : ℝ) ≤ R from hb.le) hy
      obtain ⟨h₁,h₂⟩ := hpde (parabolicPoint t y) ⟨h,he⟩
      refine ⟨χ.contDiffAt.mul h₁,?_⟩
      dsimp only [a']
      rw [retract_eq he]
      exact time_cutoff (p := parabolicPoint t y) (v := u) (χ := χ) a χ.contDiffAt h₁ h₂
    · have he := hoff t y hy
      have he' : (fun s => v s y) = fun _ => 0 := funext fun s => (hoff s y hy).self_of_nhds
      refine ⟨contDiffAt_const.congr_of_eventuallyEq he,?_⟩
      rw [he',(he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ),goff _ _ hy]
      simpa [matrixLap] using (hasDerivWithinAt_const t (Icc 0 (T : ℝ)) (0 : ℝ))
  have hsol := Frozen.whole_perturbed_hessian (B := ↑(B * (V*C))) (C := B * (G*C))
    ha hl (show 0 < (T : ℝ) from hT) (show (T : ℝ) ≤ 1 by exact_mod_cast ht) A hA a'
    (fun t h y => hap (parabolicPoint t (retract x R y)) ⟨h,retract_mem _ _⟩)
    (fun i j => control_retract (g := fun t y => a t y i j - A i j) (hab i j)) hk v g hz'
    (fun t h y => hv.1 (parabolicPoint t y) ⟨h,mem_univ _⟩)
    (continuousOn_iff_continuous_domRestrict.mpr (hv.2.continuous ha))
    (fun t h y => (hj t h y).1) (fun t h y => (hj t h y).2) hg
  have hq : cylinder x r T ⊆ S := fun _ h => ⟨h.1,mem_univ _⟩
  have hm := hsol.mono hq (show B * (G*C) / F * K ≤ B * G / F * K * C by
    rw [div_eq_mul_inv,div_eq_mul_inv]; exact le_of_eq (by ring))
  let U := fun (w : ℝ → EU → ℝ) (p : ParabolicPoint EU) =>
    fderiv ℝ (fderiv ℝ (w p.time)) p.space
  have eq (p) (h : p ∈ cylinder x r T) : U v p = U u p := by
    have hχ := χ.eventuallyEq_one_of_mem_ball (x := p.space)
      (Metric.closedBall_subset_ball (show (r : ℝ) < d from hrd) h.2)
    have he : v p.time =ᶠ[𝓝 p.space] u p.time := by
      filter_upwards [hχ] with z hz'
      change χ z * u p.time z = u p.time z
      rw [hz',Pi.one_apply,one_mul]
    exact (he.fderiv (𝕜 := ℝ)).fderiv_eq
  have h' : (cylinder x r T).domRestrict (U v) = (cylinder x r T).domRestrict (U u) :=
    funext fun p => eq _ p.property
  change Controlled α _ _ (U u)
  exact ⟨fun p h => by rw [← eq p h]; exact hm.1 _ h, h' ▸ hm.2⟩

end KAWA.Cutoff
