module

public import LeanWorkspace.KAWA.HolomorphicSubmersion
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # The complex atlas on a submersion fiber, KAWA Lemma 5.6 -/

public section
namespace KAWA

open Set Filter Function IsManifold
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace V(n) X] [ChartedSpace V(m) Y]

/-- A chart on the actual fiber is induced by the last coordinates of z.
All adapted ambient charts use the same base chart centered at y. -/
@[expose] def IsFiberSlice (f : X → Y) (y : Y) (P : V(n) ≃L[ℂ] (V(m) × V(d)))
    (z : OpenPartialHomeomorph X V(n)) (u : OpenPartialHomeomorph {p // f p = y} V(d)) : Prop :=
  z ∈ maximalAtlas I(n) ω X ∧
  (∀ p ∈ z.source, f p ∈ (chartAt V(m) y).source ∧ (P (z p)).1 = chartAt V(m) y (f p)) ∧
  (∀ p : {p // f p = y}, p ∈ u.source ↔ p.val ∈ z.source) ∧
  ∀ p ∈ u.source, u p = (P (z p.val)).2

variable {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
  {z z' : OpenPartialHomeomorph X V(n)} {u u' : OpenPartialHomeomorph {p // f p = y} V(d)}

/-- Construct a chart on the fiber with its subspace topology. -/
private theorem slice_of_chart (x : {p // f p = y}) (hx : x.val ∈ z.source)
    (hz : z ∈ maximalAtlas I(n) ω X)
    (hq : ∀ p ∈ z.source, f p ∈ (chartAt V(m) y).source ∧ (P (z p)).1 = chartAt V(m) y (f p)) :
    ∃ u : OpenPartialHomeomorph {p // f p = y} V(d),
      x ∈ u.source ∧ IsFiberSlice f y P z u := by
  classical
  let b := chartAt V(m) y
  let a := fun v : V(d) ↦ P.symm (b y, v)
  let g := fun p : {p // f p = y} ↦ (P (z p.val)).2
  let U := (Subtype.val : {p // f p = y} → X) ⁻¹' z.source
  let W := a ⁻¹' z.target
  have ha : Continuous a := P.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hg (p) (hp : p ∈ U) : a (g p) = z p.val := by
    have h : (P (z p.val)).1 = b y := (hq p.val hp).2.trans (congrArg b p.property)
    unfold a g
    rw [← h, Prod.mk.eta, P.symm_apply_apply]
  have hmem (v) (hv : v ∈ W) : f (z.symm (a v)) = y := by
    obtain ⟨ht,he⟩ := hq _ (z.map_target hv)
    apply b.injOn ht (mem_chart_source _ _)
    rw [← he, z.right_inv hv]
    unfold a
    rw [P.apply_symm_apply]
  let j := fun v : V(d) ↦ if hv : v ∈ W then (⟨z.symm (a v), hmem v hv⟩ : {p // f p = y}) else x
  have hj (v) (hv : v ∈ W) : (j v).val = z.symm (a v) := by
    simp only [j, dite_eq_left hv]
  have hm : MapsTo g U W := by
    intro p hp
    change a (g p) ∈ z.target
    rw [hg p hp]
    exact z.map_source hp
  let e : OpenPartialHomeomorph {p // f p = y} V(d) :=
    { toFun := g
      invFun := j
      source := U
      target := W
      map_source' := hm
      map_target' := by
        intro v hv
        change (j v).val ∈ z.source
        rw [hj v hv]
        exact z.map_target hv
      left_inv' := by
        intro p hp
        exact Subtype.ext ((hj _ (hm hp)).trans (by rw [hg p hp, z.left_inv hp]))
      right_inv' := by
        intro v hv
        change (P (z (j v).val)).2 = v
        rw [hj v hv, z.right_inv hv]
        unfold a
        rw [P.apply_symm_apply]
      open_source := z.open_source.preimage continuous_subtype_val
      open_target := z.open_target.preimage ha
      continuousOn_toFun := (P.continuous.comp_continuousOn
        (z.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h ↦ h))).snd
      continuousOn_invFun := by
        rw [(Topology.IsInducing.subtypeVal (t := {p | f p = y})).continuousOn_iff]
        exact (z.continuousOn_symm.comp ha.continuousOn (fun _ h ↦ h)).congr
          (fun v hv ↦ hj v hv) }
  exact ⟨e, hx, hz, hq, fun _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩

/-- A point of the fiber has constant base coordinates. -/
theorem fiber_slice_value (h : IsFiberSlice f y P z u)
    {p : {p // f p = y}} (hp : p ∈ u.source) :
    P (z p.val) = (chartAt V(m) y y, u p) :=
  Prod.ext (((h.2.1 _ ((h.2.2.1 p).mp hp)).2).trans
    (congrArg (chartAt V(m) y) p.property)) (h.2.2.2 p hp).symm

/-- In the fixed splitting, changes of fiber coordinates are the vertical
components of the ambient changes restricted to the slice over y. -/
theorem fiber_slice_transition (h : IsFiberSlice f y P z u) (h' : IsFiberSlice f y P z' u')
    {v : V(d)} (hv : v ∈ u.target) (hv' : u.symm v ∈ u'.source) :
    u' ∘ u.symm =ᶠ[𝓝 v]
      (fun t ↦ (P (z' (z.symm (P.symm (chartAt V(m) y y, t))))).2) := by
  filter_upwards [u.open_target.eventually_mem hv, (u.continuousAt_symm hv).tendsto.eventually
    (u'.open_source.eventually_mem hv')] with t ht ht'
  have hq := fiber_slice_value h (u.map_target ht)
  rw [u.right_inv ht] at hq
  rw [Function.comp_apply, h'.2.2.2 _ ht', ← hq, P.symm_apply_apply,
    z.left_inv ((h.2.2.1 _).mp (u.map_target ht))]

/-- Analyticity of the ambient change of coordinates in the maximal atlas. -/
theorem analytic_maximal_transition (hz : z ∈ maximalAtlas I(n) ω X)
    (hz' : z' ∈ maximalAtlas I(n) ω X) {p : X} (hp : p ∈ z.source) (hp' : p ∈ z'.source) :
    ContDiffAt ℂ ω (z' ∘ z.symm) (z p) := by
  have h := I(n).contDiffWithinAt_extendCoordChange' hz hz' hp hp'
  rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
  exact h

/-- The induced fiber coordinate changes are holomorphic. -/
theorem fiber_slice_analytic (h : IsFiberSlice f y P z u) (h' : IsFiberSlice f y P z' u')
    {v : V(d)} (hv : v ∈ u.target) (hv' : u.symm v ∈ u'.source) :
    ContDiffAt ℂ ω (u' ∘ u.symm) v := by
  have hc := analytic_maximal_transition h.1 h'.1
    ((h.2.2.1 _).mp (u.map_target hv)) ((h'.2.2.1 _).mp hv')
  apply ContDiffAt.congr_of_eventuallyEq _ (fiber_slice_transition h h' hv hv')
  have hq := fiber_slice_value h (u.map_target hv)
  rw [u.right_inv hv] at hq
  have hp : P.symm (chartAt V(m) y y, v) = z (u.symm v).val := by
    rw [← hq, P.symm_apply_apply]
  rw [← hp] at hc
  have hi : ContDiffAt ℂ ω (fun t : V(d) ↦ P.symm (chartAt V(m) y y, t)) v :=
    P.symm.contDiff.contDiffAt.comp v (contDiffAt_const.prodMk contDiffAt_id)
  exact (P.contDiff.contDiffAt.comp v (hc.comp v hi)).snd

variable [IsManifold I(n) ω X] [IsManifold I(m) ω Y]

/-- An analytic atlas on the actual fiber, retaining ambient charts in which
all its coordinate changes can be calculated. -/
theorem submersion_fiber_atlas (hf : ContMDiff I(n) I(m) ω f)
    (hs : ∀ x, Surjective (mfderiv I(n) I(m) f x)) (hy : y ∈ range f) :
    ∃ (P : V(n) ≃L[ℂ] (V(m) × V(n - m)))
      (z : {p // f p = y} → OpenPartialHomeomorph X V(n))
      (u : {p // f p = y} → OpenPartialHomeomorph {p // f p = y} V(n - m)),
      (∀ x, x ∈ (u x).source ∧ IsFiberSlice f y P (z x) (u x)) ∧
      ∃ c : ChartedSpace V(n - m) {p // f p = y},
        letI := c
        IsManifold I(n - m) ω {p // f p = y} ∧
        (∀ x, chartAt V(n - m) x = u x) ∧ atlas V(n - m) {p // f p = y} = range u := by
  obtain ⟨P,hP⟩ := submersion_fiber_charts hf hs hy
  choose a ha hz hq using hP
  choose b hb hh using fun x ↦ slice_of_chart x (ha x) (hz x) (hq x)
  let c : ChartedSpace V(n - m) {p // f p = y} :=
    { atlas := range b
      chartAt := b
      mem_chart_source := hb
      chart_mem_atlas := fun x ↦ mem_range_self x }
  refine ⟨P, a, b, fun x ↦ ⟨hb x,hh x⟩, c, ?_⟩
  refine ⟨?_, fun _ ↦ rfl, rfl⟩
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩ v hv
  exact (fiber_slice_analytic (hh p) (hh q) hv.1.1 hv.1.2).contDiffWithinAt

end KAWA
