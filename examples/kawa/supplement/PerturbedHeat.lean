module

public import FrozenEndpoint

/-!
# A small variable principal perturbation of the constant-coefficient flow

We solve for the effective source on the closed parabolic cylinder. The
fixed-point argument uses completeness of the target, passing the sup and
Hölder inequalities to pointwise limits of uniformly contracting iterates.
The input cylinder, output cylinder and estimation cylinder coincide.
-/

noncomputable section

namespace KAWA.Perturbed

open Set Filter MeasureTheory Matrix
open scoped Topology NNReal ENNReal Interval
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open KAWA.Frozen

section FixedPoint
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
variable {α C D : ℝ≥0} {g h : X → E}

private def Bound (α C : ℝ≥0) (g : X → E) : Prop :=
  (∀ p, ‖g p‖ ≤ C) ∧ HolderWith C α g

private theorem Bound.add (hg : Bound α C g) (hh : Bound α D h) :
    Bound α (C + D) (g + h) :=
  ⟨fun p => (norm_add_le _ _).trans (add_le_add (hg.1 p) (hh.1 p)), hg.2.add hh.2⟩

private theorem Bound.sub (hg : Bound α C g) (hh : Bound α D h) :
    Bound α (C + D) (g - h) := by
  rw [sub_eq_add_neg]
  apply hg.add
  refine ⟨fun p => by simpa using hh.1 p, fun p q => ?_⟩
  simpa only [Pi.neg_apply, edist_neg_neg] using hh.2 p q

private theorem Bound.mono (hg : Bound α C g) (hcd : C ≤ D) : Bound α D g := by
  refine ⟨fun p => (hg.1 p).trans (by exact_mod_cast hcd), fun p q => (hg.2 p q).trans ?_⟩
  gcongr

private theorem Bound.lim {s : ℕ → X → E} (hs : ∀ n, Bound α C (s n))
    (ht : ∀ p, Tendsto (fun n => s n p) atTop (𝓝 (g p))) :
    Bound α C g := by
  refine ⟨fun p => le_of_tendsto (ht p).norm (Eventually.of_forall fun n => (hs n).1 p), ?_⟩
  intro p q
  exact le_of_tendsto ((ht p).edist (ht q)) (Eventually.of_forall fun n => (hs n).2 p q)

private theorem holder_fixed_point [CompleteSpace E] {k : ℝ≥0} (hk : k < 1)
    (L : (X → E) → X → E)
    (hmap : ∀ u, Bound α C u → Bound α C (L u))
    (hcon : ∀ u v, Bound α C u → Bound α C v →
      ∀ r, Bound α r (u - v) → Bound α (k * r) (L u - L v)) :
    ∃ u, Bound α C u ∧ L u = u := by
  let s := fun n : ℕ => L^[n] 0
  have next (n : ℕ) : s (n+1) = L (s n) := Function.iterate_succ_apply' L n 0
  have hs : ∀ n, Bound α C (s n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun p => by simp [s], fun p q => ?_⟩
      simp [s]
    | succ n ih => rw [next]; exact hmap _ ih
  have hb : ∀ m n, Bound α (k ^ m * (C + C)) (s m - s (m + n)) := by
    intro m
    induction m with
    | zero =>
      intro n
      simpa using (hs 0).sub (hs n)
    | succ m ih =>
      intro n
      rw [Nat.succ_add, pow_succ', mul_assoc, next, next]
      exact hcon _ _ (hs m) (hs (m+n)) _ (ih n)
  have hc (p : X) : CauchySeq (fun n => s n p) := by
    apply cauchySeq_of_le_geometric k ((C + C : ℝ≥0) : ℝ) (by exact_mod_cast hk)
    intro n
    rw [dist_eq_norm, mul_comm]
    simpa only [Pi.sub_apply, NNReal.coe_mul, NNReal.coe_pow] using (hb n 1).1 p
  choose u hu using fun p => cauchySeq_tendsto_of_complete (hc p)
  have bu : Bound α C u := Bound.lim hs hu
  have hsu (m : ℕ) : Bound α (k ^ m * (C + C)) (s m - u) := by
    apply Bound.lim (hb m)
    intro p
    simp only [Pi.sub_apply, Nat.add_comm m]
    exact tendsto_const_nhds.sub ((hu p).comp (tendsto_add_atTop_nat m))
  refine ⟨u, bu, ?_⟩
  funext p
  have hl : Tendsto (fun m => ‖s (m + 1) p - L u p‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun m : ℕ => (k : ℝ) * ((k : ℝ) ^ m * ((C + C : ℝ≥0) : ℝ))) ?_ ?_
    · exact Eventually.of_forall fun m => by
        rw [next]
        simpa only [Pi.sub_apply, NNReal.coe_mul, NNReal.coe_pow] using!
          (hcon _ _ (hs m) bu _ (hsu m)).1 p
    · have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one k.coe_nonneg
        (by exact_mod_cast hk : (k : ℝ) < 1)
      simpa using (hpow.mul_const ((C + C : ℝ≥0) : ℝ)).const_mul (k : ℝ)
  exact (tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.mpr hl)
    ((hu p).comp (tendsto_add_atTop_nat 1)))

end FixedPoint

variable {n F : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : ℝ} {α C D : ℝ≥0}
local notation "EU" => EuclideanSpace ℝ n
local notation "BF" => BoundedContinuousFunction EU F
local notation "Q" => parabolicCylinder (Icc (0 : ℝ) T) (univ : Set EU)
local notation "R" => parabolicCylinder (Icc (0 : ℝ) (T + 1)) (univ : Set EU)

omit [DecidableEq n] [Nonempty n] [NormedSpace ℝ F] [CompleteSpace F] in
private theorem realize_source (hα : 0 < α) (g : Q → F) (hg : Bound α C g) :
    ∃ f : ℝ → BF, ∀ p : Q, f p.val.time p.val.space = g p := by
  let raw : ℝ → EU → F := fun t x =>
    if ht : t ∈ Icc 0 T then g ⟨parabolicPoint t x, ht, mem_univ x⟩ else 0
  have eq : (Q).domRestrict (fun p => raw p.time p.space) = g := by
    funext p
    simp only [domRestrict_apply, raw, dite_eq_left p.property.1]
    congr 1
  have hc (t : ℝ) : Continuous (raw t) := by
    by_cases ht : t ∈ Icc 0 T
    · exact (holderWith_slice_of_parabolicCylinder (f := raw)
        (show HolderWith C α _ from eq.symm ▸ hg.2) ht).continuous hα
    · simp only [raw, dite_eq_right ht]
      exact continuous_const
  have hb (t : ℝ) (x : EU) : ‖raw t x‖ ≤ C := by
    unfold raw
    split
    · exact hg.1 _
    · simp
  exact ⟨fun t => BoundedContinuousFunction.ofNormedAddCommGroup (raw t) (hc t) C (hb t),
    fun p => congrFun eq p⟩

private def source (g : Q → F) (t : ℝ) : BF := by
  classical
  exact if h : ∃ f : ℝ → BF, ∀ p : Q, f p.val.time p.val.space = g p then
    h.choose (min t T) else 0

omit [DecidableEq n] [Nonempty n] [NormedSpace ℝ F] [CompleteSpace F] in
private theorem source_eq (hα : 0 < α) {g : Q → F} (hg : Bound α C g) (p : Q) :
    source g p.val.time p.val.space = g p := by
  have ex := realize_source hα g hg
  unfold source
  rw [dite_eq_left ex, min_eq_left p.property.1.2]
  exact ex.choose_spec p

omit [DecidableEq n] [Nonempty n] [NormedSpace ℝ F] [CompleteSpace F] in
private theorem source_est (hα : 0 < α) (hT : 0 < T)
    {g : Q → F} (hg : Bound α C g) :
    (∀ t ∈ Icc 0 (T+1), ‖source g t‖ ≤ C) ∧
    HolderWith C α ((R).domRestrict (fun p => source g p.time p.space)) := by
  let c : R → Q := fun p =>
    ⟨parabolicPoint (min p.val.time T) p.val.space,
      ⟨le_min p.property.1.1 hT.le, min_le_right _ _⟩, mem_univ _⟩
  have he (p : R) : source g p.val.time p.val.space = g (c p) := by
    unfold source
    rw [dite_eq_left (realize_source hα g hg)]
    exact (realize_source hα g hg).choose_spec (c p)
  constructor
  · intro t ht
    apply (BoundedContinuousFunction.norm_le C.coe_nonneg).mpr
    intro x
    let p : R := ⟨parabolicPoint t x, ht, mem_univ _⟩
    exact (congrArg norm (he p)).le.trans (hg.1 _)
  · intro p q
    simp only [domRestrict_apply, he]
    refine hg.2.edist_le_of_le (x := c p) (y := c q) ?_
    change edist (parabolicPoint (min p.val.time T) p.val.space)
      (parabolicPoint (min q.val.time T) q.val.space) ≤ edist p.val q.val
    rw [edist_dist, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have hpq : dist p.val q.val = max (|p.val.time - q.val.time| ^ (1 / 2 : ℝ))
        (dist p.val.space q.val.space) := by
      simpa only [parabolicPoint_time_space] using
        dist_parabolicPoint p.val.time q.val.time p.val.space q.val.space
    rw [dist_parabolicPoint, hpq]
    refine max_le_max (Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)) le_rfl
    simpa using abs_min_sub_min_le_max p.val.time T q.val.time T

variable (A : Matrix n n ℝ) (hA : A.PosDef)
    (hα : 0 < α) (hα' : α < 1) (hT : 0 < T)
    {g h : parabolicCylinder (Icc (0 : ℝ) T) (univ : Set (EuclideanSpace ℝ n)) → F}

omit [CompleteSpace F] in
include hα hT in
private theorem time_int (hg : Bound α C g) {t : ℝ} (ht : t ∈ Ioc 0 T) (x : EU) :
    IntervalIntegrable (fun s => heatSup (t - s) (spdHeatSource A hA (source g) s) x)
      volume 0 t := by
  obtain ⟨hb, hh⟩ := source_est hα hT hg
  refine heatDuhamel_int ht.1 _ (K := C) ?_ _ ?_
  · intro s hs
    rw [spdHeatSource_norm]
    exact hb _ ⟨hs.1, hs.2.trans (ht.2.trans (le_add_of_nonneg_right zero_le_one))⟩
  · exact heatSup_timeSource_aestronglyMeasurable_of_parabolic_holder hα
      ⟨ht.1, ht.2.trans (le_add_of_nonneg_right zero_le_one)⟩ _
      (spdHeatSource_parabolic_holder A hA _ hh) x

omit [CompleteSpace F] in
include hα hT in
private theorem potential_sub (hg : Bound α C g) (hh : Bound α D h)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    frozenSolution A hA (source (g-h)) t =
      frozenSolution A hA (source g) t - frozenSolution A hA (source h) t := by
  rw [frozenSolution_eq _ _ _ ht.1, frozenSolution_eq _ _ _ ht.1,
    frozenSolution_eq _ _ _ ht.1]
  funext x
  simp only [Pi.sub_apply, spdHeatDuhamel, heatDuhamel]
  rcases ht.1.eq_or_lt with he | hp
  · subst t
    simp
  rw [← intervalIntegral.integral_sub
    (time_int A hA hα hT hg ⟨hp, ht.2⟩ _)
    (time_int A hA hα hT hh ⟨hp, ht.2⟩ _)]
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by simp [ae_iff]
  filter_upwards [hne] with s hst
  rw [uIoc_of_le hp.le]
  intro hs
  have hi := heatKernel_int (V := EU) (sub_pos.mpr (lt_of_le_of_ne hs.2 hst))
  unfold heatSup supKernel
  rw [← integral_sub (supKernel_int hi _ _) (supKernel_int hi _ _)]
  apply integral_congr_ae
  filter_upwards with y
  rw [← smul_sub]
  let p : Q := ⟨parabolicPoint s ((spdSqrtEquiv A hA)
    ((spdSqrtEquiv A hA).symm x - y)), ⟨hs.1.le, hs.2.trans ht.2⟩, mem_univ _⟩
  congr 1
  change source (g-h) p.val.time p.val.space =
    source g p.val.time p.val.space - source h p.val.time p.val.space
  rw [source_eq hα (hg.sub hh), source_eq hα hg, source_eq hα hh]
  rfl

local notation "HH" => (EU →L[ℝ] EU →L[ℝ] F)

private def response (g : Q → F) (p : Q) : HH :=
  hessianCurryEquiv EU F
    (parabolicSpatialJet 2 (frozenSolution A hA (source g)) p.val)

include hα hα' hT in
private theorem response_bound (hg : Bound α C g) :
    Bound α (C * spdHeatPotentialSchauderConst A hA α 1 1 T) (response A hA g) := by
  obtain ⟨hb, hh⟩ := source_est hα hT hg
  have he := frozenSolution_schauder hα hα' A hA _ hb hh hT (lt_add_one T)
  rw [← spdHeatPotentialSchauderConst_nnreal_mul, mul_one]
  constructor
  · intro p
    rw [response, LinearIsometryEquiv.norm_map]
    exact parabolicSpatialJet_norm_le he le_rfl p.property
  · intro p q
    unfold response
    rw [(hessianCurryEquiv EU F).isometry.edist_eq]
    exact parabolicSpatialJet_holderWith_restrict he p q

include hα hα' hT in
private theorem response_sub (hg : Bound α C g) (hh : Bound α D h) :
    response A hA (g-h) = response A hA g - response A hA h := by
  funext p
  have smooth {u : Q → F} {k : ℝ≥0} (hu : Bound α k u) :=
    (frozenSolution_closed hα hα' A hA (source u) (source_est hα hT hu).1
      (source_est hα hT hu).2 hT (lt_add_one T)).2.2.2.2.1.1 p p.property
  unfold response parabolicSpatialJet
  simp only [Pi.sub_apply]
  rw [potential_sub A hA hα hT hg hh p.property.1,
    iteratedFDeriv_sub_apply (smooth hg) (smooth hh), map_sub]

section Product

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]

private theorem bound_mk {f : X → E} (hn : ∀ p, ‖f p‖ ≤ C)
    (hd : ∀ p q, ‖f p - f q‖ ≤ C * dist p q ^ (α : ℝ)) : Bound α C f := by
  refine ⟨hn, fun p q => ?_⟩
  rw [edist_dist, edist_dist, dist_eq_norm]
  have hb := ENNReal.ofReal_le_ofReal (hd p q)
  rwa [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg] at hb

private theorem Bound.diff {f : X → E} (hf : Bound α C f) (p q : X) :
    ‖f p - f q‖ ≤ C * dist p q ^ (α : ℝ) := by
  rw [← dist_eq_norm]
  exact hf.2.dist_le _ _

private theorem Bound.smul [NormedSpace ℝ E] {b : X → ℝ} {f : X → E}
    (hb : Bound α C b) (hf : Bound α D f) :
    Bound α (2 * C * D) (fun p => b p • f p) := by
  apply bound_mk
  · intro p
    rw [norm_smul, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat]
    exact (mul_le_mul (hb.1 p) (hf.1 p) (norm_nonneg _) C.coe_nonneg).trans
      (by nlinarith [mul_nonneg C.coe_nonneg D.coe_nonneg])
  · intro p q
    have eq : b p • f p - b q • f q =
        (b p - b q) • f p + b q • (f p - f q) := by
      rw [sub_smul, smul_sub, sub_add_sub_cancel]
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    apply (add_le_add (mul_le_mul (hb.diff p q) (hf.1 p) (norm_nonneg _) (by positivity))
      (mul_le_mul (hb.1 q) (hf.diff p q) (norm_nonneg _) C.coe_nonneg)).trans
    push_cast
    exact le_of_eq (by ring)

private theorem bound_sum {ι : Type*} (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i, Bound α C (f i)) :
    Bound α (s.card * C) (fun p => ∑ i ∈ s, f i p) := by
  apply bound_mk
  · intro p
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ => (C : ℝ)) (fun i _ => (hf i).1 p)).trans ?_)
    simp
  · intro p q
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ => (C : ℝ) * dist p q ^ (α : ℝ)) (fun i _ => (hf i).diff p q)).trans ?_)
    simp [mul_assoc]

end Product

omit [DecidableEq n] [Nonempty n] [CompleteSpace F] in
private theorem entry_est {u : Q → HH} (hu : Bound α C u)
    (v w : EU) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    Bound α C (fun p => u p v w) := by
  have hnorm (H : HH) : ‖H v w‖ ≤ ‖H‖ := by
    simpa [hv, hw] using (H v).le_of_opNorm_le (H.le_opNorm v) w
  exact bound_mk (fun p => (hnorm _).trans (hu.1 p))
    (fun p q => (hnorm (u p - u q)).trans (hu.diff p q))

omit [DecidableEq n] [Nonempty n] [CompleteSpace F] in
private theorem matrix_est {u : Q → HH} {b : Q → Matrix n n ℝ}
    (hb : ∀ i j, Bound α D (fun p => b p i j)) (hu : Bound α C u) :
    Bound α (2 * (Fintype.card n : ℝ≥0)^2 * D * C)
      (fun p => matrixLap (b p) (u p)) := by
  let e := EuclideanSpace.basisFun n ℝ
  have he : ∀ i, ‖e i‖ = 1 := fun i => e.orthonormal.1 i
  have hentry (i j : n) := (hb i j).smul (entry_est hu (e i) (e j) (he i) (he j))
  have hs (i : n) := bound_sum Finset.univ _ (hentry i)
  have hs' := bound_sum Finset.univ _ hs
  rw [Finset.card_univ] at hs'
  convert hs' using 1
  · ring
  · rfl

/-- Contraction factor when every entry of the variable coefficient
perturbation has sup norm and parabolic Hölder seminorm at most `D`. -/
@[expose] public def perturbationFactor (α D : ℝ≥0) (T : ℝ) : ℝ≥0 :=
  2 * (Fintype.card n : ℝ≥0)^2 * D * spdHeatPotentialSchauderConst A hA α 1 1 T

private theorem radius_identity {k : ℝ≥0} (hk : k < 1) (c : ℝ≥0) :
    c + k * (c / (1-k)) = c / (1-k) := by
  have h : (k : ℝ) < 1 := by exact_mod_cast hk
  apply NNReal.eq
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_sub hk.le, NNReal.coe_one]
  have hn : 0 < 1 - (k : ℝ) := sub_pos.mpr h
  field_simp
  ring

include hα hα' hT in
private theorem feedback {b : Q → Matrix n n ℝ} (hb : ∀ i j, Bound α D (fun p => b p i j))
    (hg : Bound α C g) :
    Bound α (perturbationFactor A hA α D T * C)
      (fun p => matrixLap (b p) (response A hA g p)) := by
  unfold perturbationFactor
  rw [mul_assoc, mul_comm (spdHeatPotentialSchauderConst _ _ _ _ _ _)]
  exact matrix_est hb (response_bound A hA hα hα' hT hg)

include hα hα' hT in
private theorem effective_source {b : Q → Matrix n n ℝ}
    (hb : ∀ i j, Bound α D (fun p => b p i j))
    (hk : perturbationFactor A hA α D T < 1) (hg : Bound α C g) :
    ∃ v : Q → F, Bound α (C / (1 - perturbationFactor A hA α D T)) v ∧
      ∀ p, v p = g p + matrixLap (b p) (response A hA v p) := by
  let L := fun (v : Q → F) (p : Q) => g p + matrixLap (b p) (response A hA v p)
  suffices ∃ u, Bound α (C / (1 - perturbationFactor A hA α D T)) u ∧ L u = u by
    obtain ⟨u, hu, he⟩ := this
    exact ⟨u, hu, fun p => congrFun he.symm p⟩
  apply holder_fixed_point hk
  · intro u hu
    exact (hg.add (feedback A hA hα hα' hT hb hu)).mono (radius_identity hk C).le
  · intro u v hu hv r hr
    have he : L u - L v = fun p => matrixLap (b p) (response A hA (u-v) p) := by
      funext p
      simp only [L, Pi.sub_apply, add_sub_add_left_eq_sub,
        response_sub A hA hα hα' hT hu hv, matrixLap, sub_apply,
        smul_sub, Finset.sum_sub_distrib]
    rw [he]
    exact feedback A hA hα hα' hT hb hr

include hα hα' hT in
/-- A small time- and space-dependent perturbation of a fixed positive
definite principal matrix admits a zero-data classical solution with a
quantitative parabolic Schauder estimate, up to and including both time
faces. The forcing and each perturbation entry are controlled separately
in the sup and Hölder seminorms. No regularity outside this slab is used. -/
public theorem exists_perturbed_heat_closed
    (b : ℝ → EU → Matrix n n ℝ)
    (hbn : ∀ t ∈ Icc 0 T, ∀ x i j, ‖b t x i j‖ ≤ D)
    (hbh : ∀ i j, HolderWith D α
      ((Q).domRestrict fun p => b p.time p.space i j))
    (hk : perturbationFactor A hA α D T < 1)
    (f : ℝ → EU → F)
    (hfn : ∀ t ∈ Icc 0 T, ∀ x, ‖f t x‖ ≤ C)
    (hfh : HolderWith C α ((Q).domRestrict fun p => f p.time p.space)) :
    ∃ u : ℝ → EU → F, u 0 = 0 ∧
      (∀ x, fderiv ℝ (fderiv ℝ (u 0)) x = 0 ∧
        HasDerivWithinAt (fun t => u t x) (f 0 x) (Icc 0 T) 0) ∧
      IsParabolicC2On Q u ∧
      (∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun r => u r x)
        (matrixLap (A + b t x) (fderiv ℝ (fderiv ℝ (u t)) x) + f t x) t) ∧
      eParabolicC2HolderGaugeOn α Q u ≤
        ↑(C / (1 - perturbationFactor A hA α D T) *
          spdHeatPotentialSchauderConst A hA α 1 1 T) := by
  let g := (Q).domRestrict fun p => f p.time p.space
  let β := (Q).domRestrict fun p => b p.time p.space
  have hg : Bound α C g := ⟨fun p => hfn _ p.property.1 p.val.space, hfh⟩
  have hb (i j : n) : Bound α D (fun p => β p i j) :=
    ⟨fun p => hbn _ p.property.1 p.val.space i j, hbh i j⟩
  obtain ⟨v, hv, he⟩ := effective_source A hA hα hα' hT hb hk hg
  obtain ⟨hs, hh⟩ := source_est hα hT hv
  obtain ⟨hu, _, _, hpde, hreg, hest⟩ :=
    frozenSolution_closed hα hα' A hA _ hs hh hT (lt_add_one T)
  let u := frozenSolution A hA (source v)
  have hsol (t : ℝ) (ht : t ∈ Icc 0 T) (x : EU) :
      HasDerivAt (fun r => u r x)
        (matrixLap (A + b t x) (fderiv ℝ (fderiv ℝ (u t)) x) + f t x) t := by
    let p : Q := ⟨parabolicPoint t x, ht, mem_univ _⟩
    have hd : fderiv ℝ (u t) = spdHeatDuhamelGradient A hA t (source v) :=
      funext fun y => (hpde t ht y).1.fderiv
    have hr : response A hA v p = spdHeatDuhamelHessian A hA t (source v) x :=
      hessianCurryEquiv_iteratedFDeriv_two _ _ _
        (fun y => (hpde t ht y).1) (fun y => (hpde t ht y).2.1) x
    have heq : source v t x =
        f t x + matrixLap (b t x) (spdHeatDuhamelHessian A hA t (source v) x) := by
      rw [← hr]
      exact (source_eq hα hv p).trans (he p)
    have ha (H : HH) : matrixLap (A + b t x) H = matrixLap A H + matrixLap (b t x) H := by
      simp only [matrixLap, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    rw [hd, (hpde t ht x).2.1.fderiv, ha, add_assoc, add_comm _ (f t x), ← heq]
    exact (hpde t ht x).2.2.1
  refine ⟨u, hu, ?_, hreg, hsol, ?_⟩
  · intro x
    have hzero : fderiv ℝ (fderiv ℝ (u 0)) x = 0 := by
      have hu' : u 0 = 0 := hu
      rw [hu']
      simp
    have h := hsol 0 ⟨le_rfl, hT.le⟩ x
    rw [hzero] at h
    exact ⟨hzero, by simpa [matrixLap] using h.hasDerivWithinAt (s := Icc (0 : ℝ) T)⟩
  · rw [← spdHeatPotentialSchauderConst_nnreal_mul, mul_one]
    exact hest

end KAWA.Perturbed
