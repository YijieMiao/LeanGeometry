module

public import LeanGeometry.KahlerRicciFlow.ChartForcing
public import CutoffError
import all LeanGeometry.KahlerRicciFlow.ForcingApproximation
import LeanGeometry.KahlerRicciFlow.ChartPatch
import DifferentialGeometry.Analysis.Calculus.Retraction.Ball
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a chart-supported defect to the global forcing space

Retract space onto the local closed ball and clip time at both ends.
A single smooth cutoff is one on the prescribed support and is supported
inside the open coordinate ball. This permits the atlas transition estimate
with no loss depending on the length of the time interval.
-/

public section
noncomputable section
namespace KAWA

open Set Cutoff LeanGeometry
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Analysis.Schauder
open scoped Manifold Topology NNReal ContDiff

set_option maxHeartbeats 900000

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "J" => (Icc (0 : ℝ) 1)

variable (L : EuclideanSpace ℝ ι ≃L[ℝ] (Fin n → ℂ))
    (x₀ : EuclideanSpace ℝ ι) (r : ℝ≥0)

private def retractPoint (T : ℝ≥0) (p : V × ℝ) : ParabolicPoint EU :=
  parabolicPoint (projIcc 0 (T : ℝ) T.coe_nonneg p.2)
    (x₀ + ballRetraction (r : ℝ) (L.symm p.1 - x₀))

private theorem retractPoint_mem (T : ℝ≥0) (p : V × ℝ) :
    retractPoint L x₀ r T p ∈ cylinder x₀ r T := by
  refine ⟨(projIcc 0 (T : ℝ) T.coe_nonneg p.2).property, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  simp only [retractPoint, parabolicPoint_space, add_sub_cancel_left]
  exact ballRetraction_mem_closedBall r.coe_nonneg _

private theorem retractPoint_weight (T α : ℝ≥0) (p q : V × ℝ) :
    dist (retractPoint L x₀ r T p) (retractPoint L x₀ r T q) ^ (α : ℝ) ≤
      (‖L.symm.toContinuousLinearMap‖ ^ 2 + 1) ^ ((α : ℝ) / 2) *
        (dist p.1 q.1 ^ 2 + |p.2 - q.2|) ^ ((α : ℝ) / 2) := by
  let A := ‖L.symm.toContinuousLinearMap‖
  have hx : dist (x₀ + ballRetraction (r : ℝ) (L.symm p.1 - x₀))
      (x₀ + ballRetraction (r : ℝ) (L.symm q.1 - x₀)) ≤ A * dist p.1 q.1 := by
    rw [dist_add_left]
    have h := (lipschitzWith_one_ballRetraction (X := EU) r.coe_nonneg).dist_le_mul
      (L.symm p.1 - x₀) (L.symm q.1 - x₀)
    rw [NNReal.coe_one, one_mul, dist_sub_right] at h
    exact h.trans (L.symm.toContinuousLinearMap.lipschitzWith.dist_le_mul p.1 q.1)
  let d := dist (retractPoint L x₀ r T p) (retractPoint L x₀ r T q)
  have hd : 0 ≤ d := dist_nonneg
  have hsq : d ^ 2 ≤ (A ^ 2 + 1) * (dist p.1 q.1 ^ 2 + |p.2 - q.2|) := by
    rw [show d = _ from dist_parabolicPoint _ _ _ _, ← Real.sqrt_eq_rpow]
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mpr
      (max_le ?_ ?_) |>.trans_eq (Real.sq_sqrt (by positivity))
    · apply Real.sqrt_le_sqrt
      refine (abs_projIcc_sub_projIcc T.coe_nonneg).trans ?_
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans
        (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (sq_nonneg _)))
    · apply hx.trans
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow]
      exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (le_add_of_nonneg_right (abs_nonneg _)) (sq_nonneg _) (by positivity)
  have he : d ^ (α : ℝ) = (d ^ 2) ^ ((α : ℝ) / 2) := by
    rw [← Real.rpow_natCast d 2, ← Real.rpow_mul hd]
    norm_num
    congr 1
    ring
  rw [he, ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (sq_nonneg _) hsq (by positivity)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {s : Finset X} {e : X → Chart n X} {K : X → Set (Fin n → ℂ)} {α : ℝ≥0}

private theorem defect_cutoff (a : Chart n X) {S : Set X} (hs : IsCompact S)
    (hi : ∀ x ∈ S, x ∈ a.val.source ∧ L.symm (a.val x) ∈ Metric.ball x₀ (r : ℝ)) :
    ∃ ρ : X → ℝ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ x ∈ S, ρ x = 1) ∧ tsupport ρ ⊆ a.val.source ∧
      ∀ x, ρ x ≠ 0 → L.symm (a.val x) ∈ Metric.closedBall x₀ (r : ℝ) := by
  let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
  let U := a.val.source ∩ a.val ⁻¹' (L.symm ⁻¹' Metric.ball x₀ (r : ℝ))
  have hu : IsOpen U := a.val.isOpen_inter_preimage (Metric.isOpen_ball.preimage L.symm.continuous)
  obtain ⟨W,hW,hSW,hWU⟩ := normal_exists_closure_subset hs.isClosed hu (fun _ hx ↦ hi _ hx)
  have hd : Disjoint Wᶜ S := disjoint_left.mpr fun _ hx hy ↦ hx (hSW hy)
  obtain ⟨ρ,hzero,hone,-⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤)
    𝓘(ℝ, V) hW.isClosed_compl hs.isClosed hd
  have hsub : Function.support ρ ⊆ W := by
    intro x hx
    by_contra hn
    exact hx (hzero hn)
  have ht : tsupport ρ ⊆ U := (closure_mono hsub).trans hWU
  exact ⟨ρ,ρ.contMDiff,fun _ hx ↦ hone hx,ht.trans inter_subset_left,
    fun _ hx ↦ Metric.ball_subset_closedBall (ht (subset_tsupport ρ hx)).2⟩

private theorem normalized_pullback {T E : ℝ≥0} (hE : 0 < E)
    {g : ParabolicPoint EU → ℝ} (hg : Controlled α E (cylinder x₀ r T) g) :
    let C := (‖L.symm.toContinuousLinearMap‖ ^ 2 + 1) ^ ((α : ℝ) / 2)
    let u := fun p : V × ℝ ↦ g (retractPoint L x₀ r T p) / E
    (∀ p, ‖u p‖ ≤ C) ∧ ∀ p q,
      ‖u p - u q‖ ≤ C * (dist p.1 q.1 ^ 2 + |p.2 - q.2|) ^ ((α : ℝ) / 2) := by
  intro C u
  have h : (0 : ℝ) < E := by exact_mod_cast hE
  constructor
  · intro p
    have hC : 1 ≤ C := Real.one_le_rpow (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
    unfold u
    rw [norm_div, Real.norm_of_nonneg h.le]
    exact (div_le_one_of_le₀ (hg.1 _ (retractPoint_mem L x₀ r T p)) h.le).trans hC
  intro p q
  have hd := (HolderWith.restrict_iff.mp hg.2).dist_le
    (retractPoint_mem L x₀ r T p) (retractPoint_mem L x₀ r T q)
  rw [dist_eq_norm] at hd
  unfold u
  rw [← sub_div, norm_div, Real.norm_of_nonneg h.le, div_le_iff₀ h, mul_comm _ (E : ℝ)]
  exact hd.trans (mul_le_mul_of_nonneg_left (retractPoint_weight L x₀ r T α p q) h.le)

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem recover_defect (a : Chart n X) {S : Set X}
    {ρ : X → ℝ} (hone : ∀ x ∈ S, ρ x = 1) (hρ : tsupport ρ ⊆ a.val.source)
    (hb : ∀ x, ρ x ≠ 0 → L.symm (a.val x) ∈ Metric.closedBall x₀ (r : ℝ))
    (T E : ℝ≥0) (hE : 0 < E) (H : X × ℝ → ℝ)
    (hzero : ∀ x ∉ S, ∀ t ∈ Icc 0 (T : ℝ), H (x,t) = 0) (x : X) (t : ℝ) :
    let g := fun p : ParabolicPoint EU ↦ H (a.val.symm (L p.space),p.time)
    H (x,projIcc 0 (T : ℝ) T.coe_nonneg t) =
      (E : ℝ) * (ρ x * (g (retractPoint L x₀ r T (a.val x,t)) / E)) := by
  intro g
  by_cases hx : ρ x = 0
  · have hx' : x ∉ S := fun h ↦ zero_ne_one (hx.symm.trans (hone x h))
    rw [hx,zero_mul,mul_zero]
    exact hzero x hx' _ (projIcc 0 (T : ℝ) T.coe_nonneg t).property
  have hm := hb x hx
  rw [Metric.mem_closedBall,dist_eq_norm] at hm
  have hp : (0 : ℝ) < E := by exact_mod_cast hE
  have hval : g (retractPoint L x₀ r T (a.val x,t)) =
      H (x,projIcc 0 (T : ℝ) T.coe_nonneg t) := by
    simp only [g,retractPoint,parabolicPoint_time,parabolicPoint_space,
      ballRetraction_eq_self_of_mem hm,add_sub_cancel,ContinuousLinearEquiv.apply_symm_apply,
      a.val.left_inv (hρ (subset_tsupport ρ hx))]
  rw [hval,mul_left_comm, mul_div_cancel₀ _ hp.ne']
  by_cases h : x ∈ S
  · rw [hone x h,one_mul]
  · rw [hzero x h _ (projIcc 0 (T : ℝ) T.coe_nonneg t).property, mul_zero]

/-- Transfer a localized error to the fixed global forcing graph.
The constant depends on the fixed geometry, atlas, support and exponent.
The time length, error size and function are chosen afterwards. On the
rest of the unit interval the datum is continued by its last value. -/
theorem exists_chartForcing_of_controlled_support (s : Finset X)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (ha : 0 < α) (hl : α ≤ 1) (a : Chart n X)
    {S : Set X} (hs : IsCompact S)
    (hi : ∀ x ∈ S, x ∈ a.val.source ∧ L.symm (a.val x) ∈ Metric.ball x₀ (r : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T E : ℝ≥0) (H : X × ℝ → ℝ),
      (∀ x ∉ S, ∀ t ∈ Icc 0 (T : ℝ), H (x,t) = 0) →
      Controlled α E (cylinder x₀ r T)
        (fun p ↦ H (a.val.symm (L p.space),p.time)) →
      ∃ f : ↥(chartForcing s e K (α : ℝ)), ‖f‖ ≤ C * (E : ℝ) ∧
        ∀ x, ∀ t : ↥J, f.val.1 (x,t) = H (x,projIcc 0 (T : ℝ) T.coe_nonneg t.val) := by
  obtain ⟨ρ,hρ,hone,ht,hb⟩ := defect_cutoff L x₀ r a hs hi
  let D := (‖L.symm.toContinuousLinearMap‖ ^ 2 + 1) ^ ((α : ℝ) / 2)
  have hD : 0 ≤ D := by unfold D; positivity
  choose B hB hbound using fun i : ↥s ↦ exists_chartPatch_bound
    (show 0 < (α : ℝ) from by exact_mod_cast ha)
    (show (α : ℝ) ≤ 1 from by exact_mod_cast hl) hD a (e i) (hK i).1 (hK i).2 ρ hρ ht
  let C := 1 + ∑ i, B i
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hB i)
  have hCp := zero_lt_one.trans_le hC
  refine ⟨C,hCp,?_⟩
  intro T E H hzero hg
  let F := fun p : X × ℝ ↦ H (p.1,projIcc 0 (T : ℝ) T.coe_nonneg p.2)
  have hv (x : X) (t : ℝ) : ‖F (x,t)‖ ≤ E := by
    let u := projIcc 0 (T : ℝ) T.coe_nonneg t
    by_cases hx : x ∈ S
    · have hm : parabolicPoint u.val (L.symm (a.val x)) ∈ cylinder x₀ r T :=
        ⟨u.property,Metric.ball_subset_closedBall (hi x hx).2⟩
      simpa only [parabolicPoint_space,parabolicPoint_time,
        ContinuousLinearEquiv.apply_symm_apply,a.val.left_inv (hi x hx).1] using hg.1 _ hm
    · change ‖H (x,u.val)‖ ≤ E
      rw [hzero x hx _ u.property,norm_zero]
      exact E.coe_nonneg
  refine forcing_of_bound F (mul_nonneg hCp.le E.coe_nonneg)
    (fun x t ↦ (hv x t.val).trans (le_mul_of_one_le_left E.coe_nonneg hC)) ?_
  intro i z hz y hy t w
  rcases eq_or_lt_of_le (show 0 ≤ E from zero_le) with hE | hE
  · have hF (x : X) (v : ℝ) : F (x,v) = 0 := by
      have hh := hv x v
      rw [← hE,NNReal.coe_zero] at hh
      exact norm_le_zero_iff.mp hh
    rw [hF,hF,sub_self,norm_zero]
    positivity
  have hn := normalized_pullback L x₀ r hE hg
  have h := hbound i _ hn.1 hn.2 z hz y hy t w
  have he := recover_defect L x₀ r a hone ht hb T E hE H hzero
  simp only [F,he,← mul_sub,norm_mul,Real.norm_of_nonneg E.coe_nonneg]
  have hBC : B i ≤ C :=
    (Finset.single_le_sum (f := B) (fun j _ ↦ hB j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine (mul_le_mul_of_nonneg_left h E.coe_nonneg).trans ?_
  rw [← mul_assoc,mul_comm (E : ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC E.coe_nonneg) (by positivity)

/-- Extend a defect supplied only in Euclidean coordinates. The result
is zero off the prescribed compact set at every time, agrees with the
defect on the cylinder, and preserves a linear bound as the time shrinks. -/
theorem exists_chartForcing_of_local_defect (s : Finset X)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (ha : 0 < α) (hl : α ≤ 1) (a : Chart n X)
    (hm : MapsTo L (Metric.closedBall x₀ (r : ℝ)) a.val.target)
    {S : Set X} (hs : IsCompact S)
    (hi : ∀ x ∈ S, x ∈ a.val.source ∧ L.symm (a.val x) ∈ Metric.ball x₀ (r : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T E : ℝ≥0) (g : ParabolicPoint EU → ℝ),
      Controlled α E (cylinder x₀ r T) g →
      (∀ p ∈ cylinder x₀ r T, a.val.symm (L p.space) ∉ S → g p = 0) →
      ∃ f : ↥(chartForcing s e K (α : ℝ)), ‖f‖ ≤ C * (E : ℝ) ∧
        (∀ x ∉ S, ∀ t : ↥J, f.val.1 (x,t) = 0) ∧
        ∀ y ∈ Metric.closedBall x₀ (r : ℝ), ∀ t : ↥J,
          f.val.1 (a.val.symm (L y),t) = g (parabolicPoint
            (projIcc 0 (T : ℝ) T.coe_nonneg t.val) y) := by
  classical
  obtain ⟨C,hC,H⟩ := exists_chartForcing_of_controlled_support L x₀ r s hK ha hl a hs hi
  refine ⟨C,hC,?_⟩
  intro T E g hg hzero
  let F := fun p : X × ℝ ↦
    if p.1 ∈ S then g (parabolicPoint p.2 (L.symm (a.val p.1))) else 0
  have hf (x : X) (hx : x ∉ S) (t : ℝ) : F (x,t) = 0 := by simp [F,hx]
  have he (p : ParabolicPoint EU) (hp : p ∈ cylinder x₀ r T) :
      F (a.val.symm (L p.space),p.time) = g p := by
    by_cases hx : a.val.symm (L p.space) ∈ S
    · simp only [F,ite_eq_left hx,a.val.right_inv (hm hp.2),ContinuousLinearEquiv.symm_apply_apply,
        parabolicPoint_time_space]
    · rw [hf _ hx, hzero p hp hx]
  have hc : Controlled α E (cylinder x₀ r T) (fun p ↦ F (a.val.symm (L p.space),p.time)) := by
    refine ⟨fun p hp ↦ (congrArg norm (he p hp)).trans_le (hg.1 p hp),?_⟩
    have heq : ((cylinder x₀ r T).domRestrict fun p ↦ F (a.val.symm (L p.space),p.time)) =
        (cylinder x₀ r T).domRestrict g := funext fun p ↦ he p.val p.property
    rw [heq]
    exact hg.2
  obtain ⟨f,hf',heq⟩ := H T E F (fun x hx t _ ↦ hf x hx t) hc
  refine ⟨f,hf',fun x hx t ↦ (heq x t).trans (hf x hx _),?_⟩
  intro y hy t
  exact (heq _ t).trans (he (parabolicPoint (projIcc 0 (T : ℝ) T.coe_nonneg t.val) y)
    ⟨(projIcc 0 (T : ℝ) T.coe_nonneg t.val).property,hy⟩)

end KAWA
