module

public import CompactWhole
import all FreezeInteriorLocal
import all CutoffError
import DifferentialGeometry.Analysis.Calculus.Retraction.Ball

/-!
# Whole-space Hessian bounds from compactly supported local equations

Use a nonexpansive radial retraction on the coefficients, source and
solution simultaneously. It fixes the spatial ball and maps its exterior
onto the boundary, where each solution slice vanishes as a germ. The time
derivative passes through composition at a fixed spatial point. No
differentiability of the retraction at the sphere is needed. The original
Hölder constants persist, independently of the distance from the support
to the boundary.
-/

noncomputable section
namespace KAWA.Cutoff
open Set Filter Matrix
open scoped Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Calculus

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1024

variable {n : Type*} [Fintype n]
variable {α C D R T : ℝ≥0} {W : Type*} [NormedAddCommGroup W]
local notation "EU" => EuclideanSpace ℝ n
local notation "M" => Matrix n n ℝ
local notation "Q(" t ")" => parabolicCylinder (Icc (0 : ℝ) t) (univ : Set EU)

private theorem retract_continuous (x : EU) (R : ℝ≥0) : Continuous (retract x R) :=
  continuous_const.add ((lipschitzWith_one_ballRetraction (X := EU) R.coe_nonneg).continuous.comp
    (continuous_id.sub continuous_const))

private theorem retract_boundary {x y : EU} (hy : y ∉ Metric.ball x (R : ℝ)) :
    retract x R y ∈ Metric.sphere x (R : ℝ) := by
  have h : (R : ℝ) ≤ ‖y-x‖ := by
    rw [← dist_eq_norm]
    exact not_lt.mp (mt Metric.mem_ball.mpr hy)
  rw [Metric.mem_sphere,dist_eq_norm,retract,add_sub_cancel_left]
  rcases h.eq_or_lt with he | he
  · rw [ballRetraction_eq_self_of_mem he.ge,he]
  have hh := R.coe_nonneg.trans_lt he
  rw [ballRetraction,min_eq_right ((div_le_one hh).mpr he.le),norm_smul,Real.norm_of_nonneg
    (div_nonneg R.coe_nonneg hh.le),div_mul_cancel₀ _ hh.ne']

private theorem outside_germ {x : EU} {v : EU → W}
    (hb : ∀ z ∈ Metric.sphere x (R : ℝ), v =ᶠ[𝓝 z] 0)
    {y : EU} (hy : y ∉ Metric.ball x (R : ℝ)) :
    (fun z => v (retract x R z)) =ᶠ[𝓝 y] 0 :=
  ((retract_continuous x R).continuousAt (x := y)).tendsto.eventually
    (hb _ (retract_boundary hy))

private theorem retract_germ {x : EU} {v : EU → W}
    (hb : ∀ z ∈ Metric.sphere x (R : ℝ), v =ᶠ[𝓝 z] 0)
    {y : EU} (hy : y ∈ Metric.closedBall x (R : ℝ)) :
    (fun z => v (retract x R z)) =ᶠ[𝓝 y] v := by
  by_cases h : y ∈ Metric.ball x (R : ℝ)
  · filter_upwards [Metric.isOpen_ball.mem_nhds h] with z hz
    rw [retract_eq (Metric.ball_subset_closedBall hz)]
  · have hm : y ∈ Metric.sphere x (R : ℝ) := Metric.mem_sphere.mpr
      ((Metric.mem_closedBall.mp hy).antisymm (not_lt.mp (mt Metric.mem_ball.mpr h)))
    exact (outside_germ hb h).trans (hb y hm).symm

private theorem retract_slab (x : EU) (R T : ℝ≥0) :
    LipschitzWith 1 (fun p : Q(T) => (⟨parabolicPoint p.val.time (retract x R p.val.space),
      p.property.1,retract_mem _ _⟩ : cylinder x R T)) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have hpq : dist p.val q.val = max (|p.val.time - q.val.time| ^ (1 / 2 : ℝ))
      (dist p.val.space q.val.space) := by
    simpa only [parabolicPoint_time_space] using
      dist_parabolicPoint p.val.time q.val.time p.val.space q.val.space
  simp only [Subtype.dist_eq,dist_parabolicPoint,NNReal.coe_one,one_mul,hpq]
  refine max_le_max le_rfl ?_
  simpa [retract] using (lipschitzWith_one_ballRetraction (X := EU) R.coe_nonneg).dist_le_mul
    (p.val.space - x) (q.val.space - x)

private theorem retract_source {x : EU} {f : ℝ → EU → W}
    (hf : Controlled α C (cylinder x R T) (fun p => f p.time p.space)) :
    Controlled α C Q(T) (fun p => f p.time (retract x R p.space)) := by
  refine ⟨fun p hp => hf.1 (parabolicPoint p.time (retract x R p.space))
    ⟨hp.1,retract_mem _ _⟩,?_⟩
  simpa only [mul_one,NNReal.one_rpow] using! hf.2.comp (retract_slab x R T).holderWith

private theorem retract_slice [NormedSpace ℝ W] {x y : EU} {v : EU → W}
    (hb : ∀ z ∈ Metric.sphere x (R : ℝ), v =ᶠ[𝓝 z] 0)
    (hc : ContDiffAt ℝ 2 v (retract x R y)) :
    ContDiffAt ℝ 2 (fun z => v (retract x R z)) y ∧
    fderiv ℝ (fderiv ℝ (fun z => v (retract x R z))) y =
      fderiv ℝ (fderiv ℝ v) (retract x R y) := by
  by_cases h : y ∈ Metric.closedBall x (R : ℝ)
  · have he := retract_germ hb h
    rw [retract_eq h] at hc ⊢
    exact ⟨hc.congr_of_eventuallyEq he,(he.fderiv (𝕜 := ℝ)).fderiv_eq⟩
  · have h' : y ∉ Metric.ball x (R : ℝ) := fun hy => h (Metric.ball_subset_closedBall hy)
    have he := outside_germ hb h'
    have he' := hb _ (retract_boundary h')
    refine ⟨contDiffAt_const.congr_of_eventuallyEq he,?_⟩
    rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ),(he'.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    simp

variable [DecidableEq n] [Nonempty n]

/-- Each solution slice is zero as a germ on the sphere. Its extension
by zero has a global Hölder Hessian estimate, with no factor depending on
the size of the support or on the ball. Exterior data are arbitrary. -/
public theorem compact_ball_hessian_extension (K : Set M) (hc : IsCompact K)
    (hK : ∀ A ∈ K, A.PosDef) (ha : 0 < α) (hl : α < 1) :
    ∃ D : ℝ≥0, 0 < D ∧ ∃ H : ℝ≥0, ∀ (x : EU) (R T : ℝ≥0), 0 < T → T ≤ 1 →
      ∀ A ∈ K, ∀ a : ℝ → EU → M,
      (∀ p ∈ cylinder x R T, (a p.time p.space).PosDef) →
      (∀ i j, Controlled α D (cylinder x R T) (fun p => a p.time p.space i j - A i j)) →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F],
      ∀ C : ℝ≥0, ∀ u f : ℝ → EU → F,
      (∀ y ∈ Metric.closedBall x (R : ℝ), u 0 y = 0) →
      (∀ t ∈ Icc 0 (T : ℝ), ∀ z ∈ Metric.sphere x (R : ℝ), u t =ᶠ[𝓝 z] 0) →
      ContinuousOn (fun p : ParabolicPoint EU => u p.time p.space) (cylinder x R T) →
      (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (u p.time) p.space ∧
        HasDerivWithinAt (fun t => u t p.space)
          (matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (u p.time)) p.space) +
            f p.time p.space) (Icc 0 T) p.time) →
      Controlled α C (cylinder x R T) (fun p => f p.time p.space) →
      ∃ v : ℝ → EU → F, v 0 = 0 ∧
        (∀ t ∈ Icc 0 (T : ℝ), tsupport (v t) ⊆ Metric.ball x (R : ℝ) ∧
          ∀ y ∈ Metric.closedBall x (R : ℝ), v t =ᶠ[𝓝 y] u t) ∧
        Controlled α (H*C) Q(T) (fun p => fderiv ℝ (fderiv ℝ (v p.time)) p.space) := by
  obtain ⟨D,hD,H,hH⟩ := compact_whole_hessian K hc hK ha hl
  refine ⟨D,hD,H,?_⟩
  intro x R T hT ht A hA a hap hab F _ _ C u f hz hb hcu hd hf
  let ρ := retract x R
  let v := fun t y => u t (ρ y)
  let g := fun t y => f t (ρ y)
  let b := fun t y => a t (ρ y)
  have hz' : v 0 = 0 := funext fun y => hz _ (retract_mem _ _)
  refine ⟨v,hz',?_,?_⟩
  · intro t hs
    refine ⟨?_,fun y hy => retract_germ (hb t hs) hy⟩
    intro y hy
    by_contra hey
    exact notMem_tsupport_iff_eventuallyEq.mpr (outside_germ (hb t hs) hey) hy
  have mem (t : ℝ) (hs : t ∈ Icc 0 (T : ℝ)) (y : EU) :
      parabolicPoint t (ρ y) ∈ cylinder x R T := ⟨hs,retract_mem _ _⟩
  obtain ⟨B,hB⟩ := compact_cylinder.exists_bound_of_continuousOn hcu
  have cv : ContinuousOn (fun p : ParabolicPoint EU => v p.time p.space) Q(T) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hcu).comp (retract_slab x R T).continuous)
  refine hH T hT (by exact_mod_cast ht) A hA b (fun t h y => hap _ (mem t h y))
    (fun i j => control_retract (g := fun t y => a t y i j - A i j) (hab i j))
    C B v g hz' (fun t h y => hB _ (mem t h y)) cv ?_ ?_ (retract_source hf)
  · intro t h y
    exact (retract_slice (y := y) (hb t h) (hd _ (mem t h y)).1).1
  · intro t h y
    have he := (retract_slice (y := y) (hb t h) (hd _ (mem t h y)).1).2
    dsimp only [v,ρ]
    rw [he]
    exact (hd _ (mem t h y)).2

/-- For an already supported solution the estimate applies directly on
the whole slab. Only the closed spatial ball needs to satisfy the equation.
No spatial or temporal derivative bounds are assumed. -/
public theorem compact_whole_ball_hessian (K : Set M) (hc : IsCompact K)
    (hK : ∀ A ∈ K, A.PosDef) (ha : 0 < α) (hl : α < 1) :
    ∃ D : ℝ≥0, 0 < D ∧ ∃ H : ℝ≥0, ∀ (x : EU) (R T : ℝ≥0), 0 < T → T ≤ 1 →
      ∀ A ∈ K, ∀ a : ℝ → EU → M,
      (∀ p ∈ cylinder x R T, (a p.time p.space).PosDef) →
      (∀ i j, Controlled α D (cylinder x R T) (fun p => a p.time p.space i j - A i j)) →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F],
      ∀ C : ℝ≥0, ∀ u f : ℝ → EU → F,
      (∀ y ∈ Metric.closedBall x (R : ℝ), u 0 y = 0) →
      (∀ t ∈ Icc 0 (T : ℝ), tsupport (u t) ⊆ Metric.ball x (R : ℝ)) →
      ContinuousOn (fun p : ParabolicPoint EU => u p.time p.space) (cylinder x R T) →
      (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (u p.time) p.space ∧
        HasDerivWithinAt (fun t => u t p.space)
          (matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (u p.time)) p.space) +
            f p.time p.space) (Icc 0 T) p.time) →
      Controlled α C (cylinder x R T) (fun p => f p.time p.space) →
      Controlled α (H*C) Q(T) (fun p => fderiv ℝ (fderiv ℝ (u p.time)) p.space) := by
  obtain ⟨D,hD,H,hH⟩ := compact_ball_hessian_extension K hc hK ha hl
  refine ⟨D,hD,H,?_⟩
  intro x R T hT ht A hA a hap hab F _ _ C u f hz hb hcu hd hf
  have off (t) (h : t ∈ Icc 0 (T : ℝ)) (z) (he : z ∉ Metric.ball x (R : ℝ)) :
      u t =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h' => he (hb t h h')
  have hs (t) (h : t ∈ Icc 0 (T : ℝ)) (z) (he : z ∈ Metric.sphere x (R : ℝ)) :
      u t =ᶠ[𝓝 z] 0 :=
    off t h z (fun hy => (Metric.mem_ball.mp hy).ne (Metric.mem_sphere.mp he))
  obtain ⟨v,_,hv,hg⟩ := hH x R T hT ht A hA a hap hab C u f hz hs hcu hd hf
  have eq (t) (h : t ∈ Icc 0 (T : ℝ)) : u t = v t := by
    funext z
    by_cases hy : z ∈ Metric.ball x (R : ℝ)
    · exact ((hv t h).2 z (Metric.ball_subset_closedBall hy)).self_of_nhds.symm
    · exact ((off _ h _ hy).self_of_nhds).trans
        (image_eq_zero_of_notMem_tsupport (fun h' => hy ((hv t h).1 h'))).symm
  constructor
  · intro p hp
    dsimp only
    rw [eq _ hp.1]
    exact hg.1 p hp
  · intro p q
    simp only [Set.domRestrict,eq _ p.property.1,eq _ q.property.1]
    exact hg.2 p q

local notation "U(" x "," R "," T ")" =>
  parabolicCylinder (Icc (0 : ℝ) T) (Metric.ball x (R : ℝ))

/-- Data need only be given on an open ball if the support is confined
to a smaller concentric closed ball. A single extension agrees as germs
everywhere in the open ball and has the asserted global estimate.
All costs are independent of both radii. -/
public theorem compact_open_ball_hessian (K : Set M) (hc : IsCompact K)
    (hK : ∀ A ∈ K, A.PosDef) (ha : 0 < α) (hl : α < 1) :
    ∃ D : ℝ≥0, 0 < D ∧ ∃ H : ℝ≥0, ∀ (x : EU) (R r T : ℝ≥0), r < R → 0 < T → T ≤ 1 →
      ∀ A ∈ K, ∀ a : ℝ → EU → M,
      (∀ p ∈ U(x,R,T), (a p.time p.space).PosDef) →
      (∀ i j, Controlled α D (U(x,R,T)) (fun p => a p.time p.space i j - A i j)) →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F],
      ∀ C : ℝ≥0, ∀ u f : ℝ → EU → F,
      (∀ y ∈ Metric.ball x (R : ℝ), u 0 y = 0) →
      (∀ t ∈ Icc 0 (T : ℝ), ∀ y ∈ Metric.ball x (R : ℝ), y ∉ Metric.closedBall x (r : ℝ) → u t y = 0) →
      ContinuousOn (fun p : ParabolicPoint EU => u p.time p.space) (U(x,R,T)) →
      (∀ p ∈ U(x,R,T), ContDiffAt ℝ 2 (u p.time) p.space ∧
        HasDerivWithinAt (fun t => u t p.space)
          (matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (u p.time)) p.space) +
            f p.time p.space) (Icc 0 T) p.time) →
      Controlled α C (U(x,R,T)) (fun p => f p.time p.space) →
      ∃ v : ℝ → EU → F, v 0 = 0 ∧
        (∀ t ∈ Icc 0 (T : ℝ), tsupport (v t) ⊆ Metric.ball x (R : ℝ) ∧
          ∀ y ∈ Metric.ball x (R : ℝ), v t =ᶠ[𝓝 y] u t) ∧
        Controlled α (H*C) Q(T) (fun p => fderiv ℝ (fderiv ℝ (v p.time)) p.space) := by
  obtain ⟨D,hD,H,hH⟩ := compact_ball_hessian_extension K hc hK ha hl
  refine ⟨D,hD,H,?_⟩
  intro x R r T hr hT ht A hA a hap hab F _ _ C u f hz hb hcu hd hf
  obtain ⟨d,hrd,hdR⟩ := exists_between hr
  have sub : Metric.closedBall x (d : ℝ) ⊆ Metric.ball x (R : ℝ) :=
    Metric.closedBall_subset_ball (show (d : ℝ) < R from hdR)
  have sub' : cylinder x d T ⊆ U(x,R,T) := fun _ hp => ⟨hp.1,sub hp.2⟩
  have off (t) (h : t ∈ Icc 0 (T : ℝ)) (z) (he : z ∈ Metric.ball x (R : ℝ))
      (hz' : z ∉ Metric.ball x (d : ℝ)) : u t =ᶠ[𝓝 z] 0 := by
    have hzr : z ∉ Metric.closedBall x (r : ℝ) :=
      fun hy => hz' (Metric.closedBall_subset_ball (show (r : ℝ) < d from hrd) hy)
    filter_upwards [Metric.isOpen_ball.mem_nhds he,
      Metric.isClosed_closedBall.isOpen_compl.mem_nhds hzr] with y hy hy'
    exact hb t h y hy hy'
  have hs (t) (h : t ∈ Icc 0 (T : ℝ)) (z) (he : z ∈ Metric.sphere x (d : ℝ)) :
      u t =ᶠ[𝓝 z] 0 :=
    off t h z (sub (Metric.mem_closedBall.mpr (Metric.mem_sphere.mp he).le))
      (fun hy => (Metric.mem_ball.mp hy).ne (Metric.mem_sphere.mp he))
  obtain ⟨v,hv₀,hv,hg⟩ := hH x d T hT ht A hA a (fun p hp => hap p (sub' hp))
    (fun i j => (hab i j).mono sub' le_rfl) C u f (fun y hy => hz y (sub hy))
    hs (hcu.mono sub') (fun p hp => hd p (sub' hp)) (hf.mono sub' le_rfl)
  refine ⟨v,hv₀,?_,hg⟩
  intro t h
  refine ⟨(hv t h).1.trans (Metric.ball_subset_closedBall.trans sub),?_⟩
  intro z he
  by_cases hy : z ∈ Metric.ball x (d : ℝ)
  · exact (hv t h).2 z (Metric.ball_subset_closedBall hy)
  · have h' := notMem_tsupport_iff_eventuallyEq.mp (show z ∉ tsupport (v t) from
      fun hh => hy ((hv t h).1 hh))
    exact h'.trans (off t h z he hy).symm

end KAWA.Cutoff
