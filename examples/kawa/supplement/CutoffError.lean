module

public import LocalHeat
import DifferentialGeometry.Analysis.Schauder.Holder.Interpolation

/-!
# Short-time gain for localization of a zero-initial solution

First use the interior Lipschitz estimates of Qin and contributors
(DifferentialGeometry v1.0.0, Schauder.Holder.Interpolation). A zero initial
trace then controls the two lower jets in sup norm. Interpolation gives a
vanishing Hölder bound, which is passed through a bounded Hölder field of
linear maps for the lower-order part of a cutoff commutator.
-/

noncomputable section
namespace KAWA.Cutoff

open Set Filter
open scoped Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder
open KAWA.LocalHeat

variable {V F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {α T t R r M C : ℝ≥0} {u : ℝ → V → F} {x : V}
local notation "Z" => (F × (V →L[ℝ] F))

/-- Value and spatial Fréchet derivative with the product sup norm. -/
@[expose] public def lower (u : ℝ → V → F) (p : ParabolicPoint V) : Z :=
  (u p.time p.space, fderiv ℝ (u p.time) p.space)

/-- The closed spatial cylinder on which the interior bounds are measured. -/
@[expose] public def cylinder (x : V) (R T : ℝ≥0) : Set (ParabolicPoint V) :=
  parabolicCylinder (Icc (0 : ℝ) (T : ℝ)) (Metric.closedBall x (R : ℝ))

/-- The simultaneous sup and parabolic Hölder bound. -/
@[expose] public def Controlled (α L : ℝ≥0) (Q : Set (ParabolicPoint V))
    (g : ParabolicPoint V → F) : Prop :=
  (∀ p ∈ Q, ‖g p‖ ≤ L) ∧ HolderWith L α (Q.domRestrict g)

/-- Both terms tend to zero for `α < 1`; the second is the interpolation
factor for a Lipschitz function vanishing on the initial face. -/
@[expose] public def gain (α t : ℝ≥0) : ℝ≥0 :=
  t ^ (1/2 : ℝ) + (2 * t ^ (1/2 : ℝ)) ^ ((1 : ℝ) - (α : ℝ))

public theorem gain_tendsto (ha : α < 1) :
    Tendsto (gain α) (𝓝 (0 : ℝ≥0)) (𝓝 0) := by
  have h : (0 : ℝ) < 1 - (α : ℝ) := sub_pos.mpr (by exact_mod_cast ha)
  have hc : Continuous (gain α) :=
    (NNReal.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1/2)).add
      ((NNReal.continuous_rpow_const h.le).comp
        (continuous_const.mul (NNReal.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1/2))))
  have hz : gain α 0 = 0 := by
    simp only [gain, NNReal.zero_rpow (by norm_num : (1/2 : ℝ) ≠ 0), mul_zero,
      NNReal.zero_rpow h.ne', add_zero]
  simpa only [hz] using hc.tendsto 0

omit [NormedSpace ℝ V] in
public theorem cylinder_mono (hr : r ≤ R) (ht : t ≤ T) :
    cylinder x r t ⊆ cylinder x R T :=
  fun _ hp => ⟨⟨hp.1.1, hp.1.2.trans (by exact_mod_cast ht)⟩,
    Metric.closedBall_subset_closedBall (by exact_mod_cast hr) hp.2⟩

omit [NormedSpace ℝ V] [NormedSpace ℝ F] in
public theorem Controlled.mono {A B : Set (ParabolicPoint V)} {v : ParabolicPoint V → F}
    (hv : Controlled α M A v) (hBA : B ⊆ A) (hMC : M ≤ C) :
    Controlled α C B v :=
  ⟨fun p hp => (hv.1 p (hBA hp)).trans (by exact_mod_cast hMC),
    ((HolderWith.restrict_iff.mp hv.2).mono hBA).holderWith.mono hMC⟩

omit [NormedSpace ℝ V] in
/-- A field of linear maps acts on a controlled input. This covers the
zeroth and first order terms of the cutoff commutator simultaneously. -/
public theorem Controlled.apply {A : Set (ParabolicPoint V)}
    {b : ParabolicPoint V → F →L[ℝ] G} {v : ParabolicPoint V → F}
    (hb : Controlled α M A b) (hv : Controlled α C A v) :
    Controlled α (2 * M * C) A (fun p => b p (v p)) := by
  constructor
  · intro p hp
    have h := ((b p).le_opNorm (v p)).trans
      (mul_le_mul (hb.1 _ hp) (hv.1 _ hp) (norm_nonneg _) M.coe_nonneg)
    refine h.trans ?_
    push_cast
    nlinarith [mul_nonneg M.coe_nonneg C.coe_nonneg]
  · intro p q
    have hdiff : b p (v p) - b q (v q) = (b p - b q) (v p) + b q (v p - v q) := by
      rw [sub_apply, map_sub, sub_add_sub_cancel]
    have hb' := hb.2.dist_le p q
    have hv' := hv.2.dist_le p q
    simp only [dist_eq_norm, domRestrict_apply] at hb' hv'
    have hd : ‖b p (v p) - b q (v q)‖ ≤ ((2 * M * C : ℝ≥0) : ℝ) * dist p q ^ (α : ℝ) := by
      rw [hdiff]
      apply (norm_add_le _ _).trans
      apply (add_le_add ((b p - b q).le_opNorm (v p)) ((b q).le_opNorm (v p - v q))).trans
      apply (add_le_add (mul_le_mul hb' (hv.1 _ p.2) (norm_nonneg _) (by positivity))
        (mul_le_mul (hb.1 _ q.2) hv' (norm_nonneg _) M.coe_nonneg)).trans
      push_cast
      exact le_of_eq (by ring)
    rw [edist_dist, edist_dist, dist_eq_norm]
    have he := ENNReal.ofReal_le_ofReal hd
    rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg] at he

private theorem lower_lip (hr : r < R) (hu : IsParabolicC2On (cylinder x R T) u)
    (h : eParabolicC2HolderGaugeOn α (cylinder x R T) u ≤ C) :
    LipschitzOnWith ((5 + 2 / (R-r)) * C) (lower u) (cylinder x r T) := by
  let Q := parabolicCylinder (Icc (0 : ℝ) (T : ℝ)) (Metric.ball x (R : ℝ))
  have hsub : Q ⊆ cylinder x R T := fun _ hp => ⟨hp.1, Metric.ball_subset_closedBall hp.2⟩
  have hu' : IsParabolicC2On Q u :=
    ⟨fun p hp => hu.1 p (hsub hp), fun p hp => hu.2 p (hsub hp)⟩
  have hj := lipschitzOnWith_parabolicSpatialJet_one_of_buffered_ball
    (convex_Icc _ _) x (r := r) (R-r) (tsub_pos_of_lt hr)
    (by rw [NNReal.coe_sub hr.le]; linarith)
    hu' ((eParabolicC2HolderGaugeOn_mono hsub α u).trans h)
  have hv := (lipschitzOnWith_parabolicValue_of_parabolicC2HolderGaugeOn_of_convex
    (convex_Icc _ _) (convex_closedBall x (R : ℝ)) hu h).mono
      (cylinder_mono hr.le le_rfl)
  let e := continuousMultilinearCurryFin1 ℝ V F
  have he (p : ParabolicPoint V) : e (parabolicSpatialJet 1 u p) =
      fderiv ℝ (u p.time) p.space := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [e, parabolicSpatialJet, continuousMultilinearCurryFin1_apply,
      iteratedFDeriv_one_apply, Fin.snoc_zero]
  have hd : LipschitzOnWith (bufferedParabolicSpatialGradientConst C (R-r))
      (fun p => fderiv ℝ (u p.time) p.space) (cylinder x r T) := by
    intro p hp q hq
    dsimp only
    rw [← he p, ← he q, e.isometry.edist_eq]
    exact hj hp hq
  have hc : max (2 * C) (bufferedParabolicSpatialGradientConst C (R-r)) =
      (5 + 2 / (R-r)) * C := by
    unfold bufferedParabolicSpatialGradientConst
    rw [max_eq_right (by
      exact le_trans (show 2 * C ≤ 5 * C by gcongr; norm_num) (le_add_right le_rfl))]
    ring
  rw [← hc]
  exact hv.prodMk hd

omit [NormedSpace ℝ V] [NormedSpace ℝ F] in
private theorem short_bound {v : ParabolicPoint V → F} {L : ℝ≥0} (ha : α ≤ 1)
    (hl : LipschitzOnWith L v (cylinder x r T))
    (hz : ∀ y ∈ Metric.closedBall x (r : ℝ), v (parabolicPoint 0 y) = 0)
    (ht : t ≤ T) : Controlled α (gain α t * L) (cylinder x r t) v := by
  let S := cylinder x r t
  let d : ℝ≥0 := t ^ (1/2 : ℝ)
  have hl' := hl.mono (cylinder_mono le_rfl ht)
  have hn : ∀ p ∈ S, ‖v p‖ ≤ (d * L : ℝ≥0) := by
    intro p hp
    let q := parabolicPoint 0 p.space
    have hq : q ∈ S := ⟨⟨le_rfl, t.coe_nonneg⟩, hp.2⟩
    have hd : dist p q ≤ (d : ℝ) := by
      conv_lhs => lhs; rw [← parabolicPoint_time_space p]
      rw [show q = parabolicPoint 0 p.space from rfl, dist_parabolicPoint,
        sub_zero, abs_of_nonneg hp.1.1, dist_self]
      apply max_le _ d.coe_nonneg
      rw [show d = t ^ (1/2 : ℝ) from rfl, NNReal.coe_rpow]
      exact Real.rpow_le_rpow hp.1.1 hp.1.2 (by norm_num)
    have hq0 : v q = 0 := hz _ hp.2
    have hu := hl'.dist_le_mul p hp q hq
    rw [hq0, dist_zero_right] at hu
    rw [NNReal.coe_mul, mul_comm]
    exact hu.trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg)
  have hzero : HolderWith (2 * (d * L)) 0 (S.domRestrict v) :=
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

/-- A quantitative lower-jet estimate on every smaller spatial ball.
For arbitrary input size `C` the gain multiplies `C`, even when `C = 0`. -/
public theorem lower_control (ha : α ≤ 1) (hr : r < R) (ht : t ≤ T)
    (hz : u 0 = 0) (hu : IsParabolicC2On (cylinder x R T) u)
    (h : eParabolicC2HolderGaugeOn α (cylinder x R T) u ≤ ↑(M * C)) :
    Controlled α (gain α t * ((5 + 2 / (R-r)) * M) * C) (cylinder x r t) (lower u) := by
  rw [mul_assoc, mul_assoc _ M C]
  exact short_bound ha (lower_lip hr hu h) (fun y _ => by simp [lower, hz]) ht

/-- A choice of time, independent of the source, the solution, and the
particular coefficient field with the given bound. It controls the lower
jets and any Hölder linear combination of them on all shorter times. -/
public theorem exists_cutoff_time
    (ha : α < 1) (hr : r < R) (hT : 0 < T)
    (x : V) (M B ε : ℝ≥0) (he : 0 < ε) :
    ∃ τ : ℝ≥0, 0 < τ ∧ τ ≤ T ∧ ∀ t ≤ τ, ∀ C : ℝ≥0, ∀ u : ℝ → V → F,
      u 0 = 0 → IsParabolicC2On (cylinder x R T) u →
      eParabolicC2HolderGaugeOn α (cylinder x R T) u ≤ ↑(M * C) →
      Controlled α (ε * C) (cylinder x r t) (lower u) ∧
      ∀ b : ParabolicPoint V → Z →L[ℝ] G,
        Controlled α B (cylinder x r t) b →
        Controlled α (ε * C) (cylinder x r t) (fun p => b p (lower u p)) := by
  let k := fun t => gain α t * ((5 + 2 / (R-r)) * M)
  have hk : Tendsto k (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul] using! (gain_tendsto ha).mul_const ((5 + 2 / (R-r)) * M)
  have hb : Tendsto (fun t => 2 * B * k t) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (hk.const_mul (2 * B))
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp
    ((hk.eventually (gt_mem_nhds he)).and (hb.eventually (gt_mem_nhds he)))
  let d : ℝ≥0 := ⟨δ/2, (half_pos hδ).le⟩
  refine ⟨min T d, lt_min hT (half_pos hδ), min_le_left _ _, ?_⟩
  intro t ht C u hz hu hg
  have hdist : dist t 0 < δ := by
    change dist (t : ℝ) (0 : ℝ) < δ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg t.coe_nonneg]
    exact (NNReal.coe_le_coe.mpr (ht.trans (min_le_right _ _))).trans_lt (half_lt_self hδ)
  obtain ⟨h₁, h₂⟩ := hd hdist
  have hlow : Controlled α (k t * C) (cylinder x r t) (lower u) :=
    lower_control ha.le hr (ht.trans (min_le_left _ _)) hz hu hg
  refine ⟨hlow.mono Subset.rfl (by gcongr), ?_⟩
  intro b hb'
  apply (hb'.apply hlow).mono Subset.rfl
  rw [← mul_assoc]
  gcongr

omit [NormedSpace ℝ V] [NormedSpace ℝ F] in
private theorem prolong {f : ℝ → V → F}
    (hf : Controlled α C (cylinder x R t) (fun p => f p.time p.space)) (T : ℝ≥0) :
    Controlled α C (cylinder x R T) (fun p => f (min p.time t) p.space) := by
  let c : cylinder x R T → cylinder x R t := fun p =>
    ⟨parabolicPoint (min p.val.time t) p.val.space,
      ⟨le_min p.property.1.1 t.coe_nonneg, min_le_right _ _⟩, p.property.2⟩
  constructor
  · intro p hp
    exact hf.1 _ (c ⟨p, hp⟩).property
  · intro p q
    refine hf.2.edist_le_of_le (x := c p) (y := c q) ?_
    change edist (parabolicPoint (min p.val.time t) p.val.space)
      (parabolicPoint (min q.val.time t) q.val.space) ≤ edist p.val q.val
    rw [edist_dist, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have hpq : dist p.val q.val = max (|p.val.time - q.val.time| ^ (1 / 2 : ℝ))
        (dist p.val.space q.val.space) := by
      simpa only [parabolicPoint_time_space] using
        dist_parabolicPoint p.val.time q.val.time p.val.space q.val.space
    rw [dist_parabolicPoint, hpq]
    refine max_le_max (Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)) le_rfl
    simpa using abs_min_sub_min_le_max p.val.time (t : ℝ) q.val.time (t : ℝ)

open DifferentialGeometry.Analysis.Parabolic.Euclidean
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [CompleteSpace F]
local notation "EU" => EuclideanSpace ℝ n

/-- Short-time version of the local solution. First choose a spatial
radius and an estimate. Then, for every smaller ball and tolerance, one
common time works for all sources, including sources only controlled up
to that shortened time. No boundary values are prescribed on the side.
Any bounded Hölder zeroth- and first-order operator has small output. -/
public theorem exists_local_solution_with_cutoff_control
    (x₀ : EU) (a : ℝ → EU → Matrix n n ℝ) (hA : (a 0 x₀).PosDef)
    (hα : 0 < α) (ha : α < 1) (hR : 0 < R)
    (hcoef : ∀ i j, HolderWith M α
      ((cylinder x₀ R (R^2)).domRestrict fun p => a p.time p.space i j)) :
    ∃ s : ℝ≥0, 0 < s ∧ s ≤ R ∧ ∃ K : ℝ≥0, ∀ r < s, ∀ B ε : ℝ≥0, 0 < ε →
      ∃ τ : ℝ≥0, 0 < τ ∧ τ ≤ s^2 ∧ ∀ t ≤ τ, ∀ C : ℝ≥0, ∀ f : ℝ → EU → F,
      Controlled α C (cylinder x₀ s t) (fun p => f p.time p.space) →
      ∃ u : ℝ → EU → F, u 0 = 0 ∧ IsParabolicC2On (cylinder x₀ s t) u ∧
        (∀ p ∈ cylinder x₀ s t, HasDerivAt (fun z => u z p.space)
          (matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (u p.time)) p.space)
            + f p.time p.space) p.time) ∧
        eParabolicC2HolderGaugeOn α (cylinder x₀ s t) u ≤ ↑(K*C) ∧
        Controlled α (ε * C) (cylinder x₀ r t) (lower u) ∧
        ∀ b : ParabolicPoint EU → (F × (EU →L[ℝ] F)) →L[ℝ] G,
          Controlled α B (cylinder x₀ r t) b →
          Controlled α (ε * C) (cylinder x₀ r t) (fun p => b p (lower u p)) := by
  unfold cylinder at hcoef
  rw [NNReal.coe_pow] at hcoef
  obtain ⟨s, hs, hsR, K, solve⟩ :=
    exists_local_heat_radius (F := F) x₀ a hA hα ha hR hcoef
  refine ⟨s, hs, hsR, K, ?_⟩
  intro ρ hρ B ε hε
  obtain ⟨τ, hτ, hτ', choice⟩ := exists_cutoff_time (F := F) (G := G)
    ha hρ (pow_pos hs 2) x₀ K B ε hε
  refine ⟨τ, hτ, hτ', ?_⟩
  intro d hd L f hf
  have he := prolong (f := f) hf (s^2)
  unfold cylinder at he
  rw [NNReal.coe_pow] at he
  obtain ⟨u, hz, hu, hp, hg⟩ := solve L (fun z y => f (min z d) y) he.1 he.2
  have hfull : IsParabolicC2On (cylinder x₀ s (s^2)) u := by
    unfold cylinder
    rw [NNReal.coe_pow]
    exact hu
  have hbound : eParabolicC2HolderGaugeOn α (cylinder x₀ s (s^2)) u ≤ ↑(K * L) := by
    unfold cylinder
    rw [NNReal.coe_pow]
    exact hg
  have hsub : cylinder x₀ s d ⊆ cylinder x₀ s (s^2) :=
    cylinder_mono le_rfl (hd.trans hτ')
  refine ⟨u, hz, ⟨fun p h => hfull.1 p (hsub h), fun p h => hfull.2 p (hsub h)⟩, ?_,
    (eParabolicC2HolderGaugeOn_mono hsub α u).trans hbound, choice d hd L u hz hfull hbound⟩
  intro p h
  have htime := (hsub h).1
  rw [NNReal.coe_pow] at htime
  simpa only [min_eq_left h.1.2] using hp p.time htime p.space h.2

section ScalarCutoff

local notation "Jet" => (ℝ × (EU →L[ℝ] ℝ))

private theorem product_hessian {g h : V → ℝ}
    (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) (v w : V) :
    fderiv ℝ (fderiv ℝ (g * h)) x v w =
      g x * fderiv ℝ (fderiv ℝ h) x v w + h x * fderiv ℝ (fderiv ℝ g) x v w +
        fderiv ℝ g x v * fderiv ℝ h x w + fderiv ℝ g x w * fderiv ℝ h x v := by
  have h₁ := (hg.differentiableAt (by norm_num)).hasFDerivAt.smul
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have h₂ := (hh.differentiableAt (by norm_num)).hasFDerivAt.smul
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have he : fderiv ℝ (g * h) =ᶠ[𝓝 x] g • fderiv ℝ h + h • fderiv ℝ g := by
    filter_upwards [hg.eventually (by simp), hh.eventually (by simp)] with y hy hy'
    exact fderiv_mul (hy.differentiableAt (by norm_num)) (hy'.differentiableAt (by norm_num))
  rw [((h₁.add h₂).congr_of_eventuallyEq he).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- For a fixed spatial cutoff, the coefficients of the two first-order
terms and the zeroth-order term in the product rule for the principal
part. No symmetry of the matrix is assumed. -/
@[expose] public def cutoffCoefficient (a : ℝ → EU → Matrix n n ℝ) (χ : EU → ℝ)
    (p : ParabolicPoint EU) : Jet →L[ℝ] ℝ :=
  let e := EuclideanSpace.basisFun n ℝ
  let value := ContinuousLinearMap.fst ℝ ℝ (EU →L[ℝ] ℝ)
  let grad := fun i => (ContinuousLinearMap.apply ℝ ℝ (e i)).comp
    (ContinuousLinearMap.snd ℝ ℝ (EU →L[ℝ] ℝ))
  ∑ i, ∑ j, a p.time p.space i j •
    (fderiv ℝ (fderiv ℝ χ) p.space (e i) (e j) • value +
      fderiv ℝ χ p.space (e i) • grad j + fderiv ℝ χ p.space (e j) • grad i)

omit [Nonempty n] [DecidableEq n] in
/-- Product rule with the sign convention of the heat equation:
the residual of the localized solution is the localized source minus
`cutoffCoefficient` applied to its lower jets. -/
public theorem cutoff_identity
    {v : ℝ → EU → ℝ} {χ : EU → ℝ} {p : ParabolicPoint EU} {g : ℝ}
    (a : ℝ → EU → Matrix n n ℝ) (hc : ContDiffAt ℝ 2 χ p.space)
    (hv : ContDiffAt ℝ 2 (v p.time) p.space)
    (hp : HasDerivAt (fun t => v t p.space)
      (matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (v p.time)) p.space) + g) p.time) :
    deriv (fun t => χ p.space * v t p.space) p.time -
      matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (χ * v p.time)) p.space) =
        χ p.space * g - cutoffCoefficient a χ p (lower v p) := by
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
  rw [(hp.const_mul (χ p.space)).deriv, h]
  ring

end ScalarCutoff

omit [NormedSpace ℝ V] in
private theorem compact_cylinder [ProperSpace V] : IsCompact (cylinder x R T) := by
  let f : ℝ × V → ParabolicPoint V := fun p => parabolicPoint p.1 p.2
  have hc : Continuous f :=
    (Metric.Snowflaking.continuous_toSnowflaking.comp continuous_fst).prodMk continuous_snd
  have he : cylinder x R T =
      f '' (Icc 0 (T : ℝ) ×ˢ Metric.closedBall x (R : ℝ)) := by
    ext p
    constructor
    · exact fun hp => ⟨(p.time, p.space), hp, parabolicPoint_time_space p⟩
    · rintro ⟨q, hq, rfl⟩
      exact hq
  rw [he]
  exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image hc

omit [NormedSpace ℝ V] [NormedSpace ℝ F] in
omit [CompleteSpace F] in
private theorem of_holder [ProperSpace V] (ha : 0 < α) {g : ParabolicPoint V → F}
    (hg : HolderWith C α ((cylinder x R T).domRestrict g)) :
    ∃ L, Controlled α L (cylinder x R T) g := by
  have hc := continuousOn_iff_continuous_domRestrict.mpr (hg.continuous ha)
  obtain ⟨K, hK⟩ := compact_cylinder.exists_bound_of_continuousOn hc
  let B : ℝ≥0 := ⟨max K 0, le_max_right _ _⟩
  refine ⟨max B C, ?_, hg.mono (le_max_right _ _)⟩
  intro p hp
  exact (hK p hp).trans ((show K ≤ (B : ℝ) from le_max_left _ _).trans
    (NNReal.coe_le_coe.mpr (le_max_left _ _)))

omit [CompleteSpace F] in
private theorem of_spatial [ProperSpace V] (ha : α ≤ 1)
    {g : V → F} (hg : ContDiff ℝ 1 g) :
    ∃ L, Controlled α L (cylinder x R T) (fun p => g p.space) := by
  obtain ⟨K, hK⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall x (R : ℝ)) (isCompact_closedBall _ _)
  obtain ⟨D, hD⟩ := (isCompact_closedBall x (R : ℝ)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  let B : ℝ≥0 := ⟨max D 0, le_max_right _ _⟩
  have hnorm (p : ParabolicPoint V) (hp : p ∈ cylinder x R T) : ‖g p.space‖ ≤ B :=
    (hD _ hp.2).trans (le_max_left _ _)
  let w := (cylinder x R T).domRestrict fun p => g p.space
  have hz : HolderWith (2 * B) 0 w := holderWith_zero_of_norm_le (fun p => hnorm p p.2)
  have hl : LipschitzWith K w := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    apply (hK.dist_le_mul p.val.space p.2.2 q.val.space q.2.2).trans
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) K.coe_nonneg
  exact ⟨max (2*B) K, fun p hp => (hnorm p hp).trans
    (NNReal.coe_le_coe.mpr ((show B ≤ 2*B by rw [two_mul]; exact le_add_right le_rfl).trans (le_max_left _ _))),
    hz.of_le_of_le hl.holderWith (by positivity) ha⟩

omit [NormedSpace ℝ V] [NormedSpace ℝ F] in
omit [CompleteSpace F] in
private theorem sum_control {ι : Type*} (s : Finset ι) {f : ι → ParabolicPoint V → F}
    (hf : ∀ i, ∃ L, Controlled α L (cylinder x R T) (f i)) :
    ∃ L, Controlled α L (cylinder x R T) (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0, fun _ _ => by simp, HolderWith.zero⟩
  | @insert i s hi ih =>
    obtain ⟨K, hk⟩ := hf i
    obtain ⟨B, hb⟩ := ih
    simp only [Finset.sum_insert hi]
    exact ⟨K+B, fun p hp => (norm_add_le _ _).trans (add_le_add (hk.1 p hp) (hb.1 p hp)),
      hk.2.add hb.2⟩

omit [NormedSpace ℝ V] in
omit [CompleteSpace F] in
private theorem smul_control {f : ParabolicPoint V → ℝ} {g : ParabolicPoint V → F}
    (hf : Controlled α C (cylinder x R T) f) (hg : Controlled α M (cylinder x R T) g) :
    ∃ L, Controlled α L (cylinder x R T) (fun p => f p • g p) := by
  let A := ContinuousLinearMap.lsmul ℝ ℝ (E := F)
  have ha : Controlled α ‖A‖₊ (cylinder x R T) (fun _ => A) :=
    ⟨fun _ _ => le_rfl, HolderWith.const⟩
  exact ⟨_, (ha.apply hf).apply hg⟩

omit [DecidableEq n] [Nonempty n] in
/-- The commutator field of a spatial `C³` cutoff automatically has a
finite parabolic Hölder bound on the whole cylinder. -/
public theorem exists_cutoff_coefficient_bound
    (x₀ : EU) (a : ℝ → EU → Matrix n n ℝ) {χ : EU → ℝ} (hc : ContDiff ℝ 3 χ)
    (hα : 0 < α) (ha : α ≤ 1) (hcoef : ∀ i j, HolderWith M α
      ((cylinder x₀ R T).domRestrict fun p => a p.time p.space i j)) :
    ∃ B, Controlled α B (cylinder x₀ R T) (cutoffCoefficient a χ) := by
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
  have hentry (i j : n) : ∃ L, Controlled α L (cylinder x₀ R T)
      (fun p => a p.time p.space i j • H i j p.space) := by
    obtain ⟨_, hf⟩ := of_holder hα (hcoef i j)
    obtain ⟨_, hg⟩ := of_spatial (x := x₀) (R := R) (T := T) ha (smooth i j)
    exact smul_control hf hg
  exact sum_control Finset.univ (fun i => sum_control Finset.univ (hentry i))

/-- On any strictly smaller ball a single time choice works for all input
sizes and all sources. Both lower jets and the actual scalar cutoff error
`χ f − (∂ₜ − a : D²)(χ u)` have sup norm and Hölder seminorm at most
`ε * C`. The solution, principal equation and estimates have a common
witness. The source need only be controlled on the shortened cylinder. -/
public theorem exists_local_solution_with_small_error
    (x₀ : EU) (a : ℝ → EU → Matrix n n ℝ) (hA : (a 0 x₀).PosDef)
    (hα : 0 < α) (ha : α < 1) (hR : 0 < R)
    (hcoef : ∀ i j, HolderWith M α
      ((cylinder x₀ R (R^2)).domRestrict fun p => a p.time p.space i j)) :
    ∃ s : ℝ≥0, 0 < s ∧ s ≤ R ∧ ∃ K : ℝ≥0, ∀ r < s, ∀ χ : EU → ℝ,
      ContDiff ℝ 3 χ → ∀ ε : ℝ≥0, 0 < ε →
      ∃ τ : ℝ≥0, 0 < τ ∧ τ ≤ s^2 ∧ ∀ t ≤ τ, ∀ C : ℝ≥0, ∀ f : ℝ → EU → ℝ,
      Controlled α C (cylinder x₀ s t) (fun p => f p.time p.space) →
      ∃ u : ℝ → EU → ℝ, u 0 = 0 ∧ IsParabolicC2On (cylinder x₀ s t) u ∧
        (∀ p ∈ cylinder x₀ s t, HasDerivAt (fun z => u z p.space)
          (matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (u p.time)) p.space)
            + f p.time p.space) p.time) ∧
        eParabolicC2HolderGaugeOn α (cylinder x₀ s t) u ≤ ↑(K*C) ∧
        Controlled α (ε * C) (cylinder x₀ r t) (lower u) ∧
        Controlled α (ε * C) (cylinder x₀ r t) (fun p =>
          χ p.space * f p.time p.space -
            (deriv (fun z => χ p.space * u z p.space) p.time -
             matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (χ * u p.time)) p.space))) := by
  obtain ⟨s, hs, hsR, K, solve⟩ := exists_local_solution_with_cutoff_control
    (F := ℝ) (G := ℝ) x₀ a hA hα ha hR hcoef
  refine ⟨s, hs, hsR, K, ?_⟩
  intro ρ hρ χ hc ε hε
  obtain ⟨B, hb⟩ := exists_cutoff_coefficient_bound x₀ a hc hα ha.le hcoef
  obtain ⟨τ, hτ, hτ', short⟩ := solve ρ hρ B ε hε
  refine ⟨τ, hτ, hτ', ?_⟩
  intro d hd L f hf
  obtain ⟨u, hz, hu, hp, hest, hlo, hcut⟩ := short d hd L f hf
  refine ⟨u, hz, hu, hp, hest, hlo, ?_⟩
  have hfull : cylinder x₀ ρ d ⊆ cylinder x₀ R (R^2) :=
    cylinder_mono (hρ.le.trans hsR) ((hd.trans hτ').trans (by gcongr))
  have hlow := hcut _ (hb.mono hfull le_rfl)
  have he (p : ParabolicPoint EU) (h : p ∈ cylinder x₀ ρ d) :
      χ p.space * f p.time p.space -
        (deriv (fun z => χ p.space * u z p.space) p.time -
         matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (χ * u p.time)) p.space)) =
        cutoffCoefficient a χ p (lower u p) := by
    have h' : p ∈ cylinder x₀ s d := cylinder_mono hρ.le le_rfl h
    rw [cutoff_identity a (hc.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (hu.1 p h') (hp p h'), sub_sub_cancel]
  constructor
  · intro p h
    dsimp only
    rw [he p h]
    exact hlow.1 p h
  · intro p q
    simp only [domRestrict_apply, he p p.property, he q q.property]
    exact hlow.2 p q

end KAWA.Cutoff
