module

public import CTNormalDensityLinear
public import LeanGeometry.Geometry.Kahler.GlobalPotential
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.Clopen

/-!
# Density of points of injective differential

The source is a preconnected complex manifold. No dimension inequality or
compactness assumption is needed beyond the existence of one injective
differential. In a source chart mapping into a fixed target chart, the
identity theorem for a determinant propagates full rank in the sense of
density. Thus the closure of the injective locus is both open and closed.
-/

public section
noncomputable section
namespace KAWA.CT
open Set Filter IsManifold
open scoped ContDiff Topology Manifold
local notation "V(" d ")" => (Fin d → ℂ)
local notation "J(" d ")" => 𝓘(ℂ,V(d))

variable {m n : ℕ} {Y X : Type*}
  [TopologicalSpace Y] [ChartedSpace V(m) Y] [IsManifold J(m) ω Y]
  [TopologicalSpace X] [ChartedSpace V(n) X] [IsManifold J(n) ω X]
  (f : C^ω⟮J(m), Y; J(n), X⟯)

private theorem injective_comp_iff {A B C D : Type*} {q : A → B} {r : B → C} {s : C → D}
    (hq : Function.Bijective q) (hs : Function.Injective s) :
    Function.Injective (s ∘ r ∘ q) ↔ Function.Injective r := by
  refine ⟨fun h x y he ↦ ?_, fun h ↦ hs.comp (h.comp hq.1)⟩
  obtain ⟨u, rfl⟩ := hq.2 x
  obtain ⟨v, rfl⟩ := hq.2 y
  exact congrArg q (h (congrArg s he))

/-- The ordinary differential in any pair of holomorphic charts is
injective exactly when the manifold differential is injective. -/
theorem injective_fderiv_chart_iff (e : Chart m Y) (d : Chart n X) {z : V(m)}
    (hz : z ∈ e.val.target) (hd : f (e.val.symm z) ∈ d.val.source) :
    Function.Injective (fderiv ℂ (d.val ∘ f ∘ e.val.symm) z) ↔
      Function.Injective (mfderiv J(m) J(n) f (e.val.symm z)) := by
  have he' := (mdifferentiable_of_mem_atlas (I := J(m)) e.property).symm
  have hd' := mdifferentiable_of_mem_atlas (I := J(n)) d.property
  have hf := (f.contMDiff (e.val.symm z)).mdifferentiableAt (by simp)
  have hf' := hf.comp z (he'.mdifferentiableAt hz)
  have h := mfderiv_comp z (hd'.mdifferentiableAt hd) hf'
  rw [mfderiv_eq_fderiv, mfderiv_comp z hf (he'.mdifferentiableAt hz)] at h
  have hi := injective_comp_iff (r := fderiv ℂ (d.val ∘ f ∘ e.val.symm) z)
    (NormedSpace.fromTangentSpace (𝕜 := ℂ) z).bijective
    (NormedSpace.fromTangentSpace (𝕜 := ℂ) ((d.val ∘ f ∘ e.val.symm) z)).symm.injective
  refine hi.symm.trans ?_
  change Function.Injective (⇑((NormedSpace.fromTangentSpace (𝕜 := ℂ)
    ((d.val ∘ f ∘ e.val.symm) z)).symm.toContinuousLinearMap.comp
      ((fderiv ℂ (d.val ∘ f ∘ e.val.symm) z).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℂ) z).toContinuousLinearMap))) ↔ _
  rw [h]
  exact injective_comp_iff (r := mfderiv J(m) J(n) f (e.val.symm z))
    (he'.mfderiv_bijective hz) (hd'.mfderiv_injective hd)

theorem contDiffAt_holomorphic_chart (e : Chart m Y) (d : Chart n X) {z : V(m)}
    (hz : z ∈ e.val.target) (hd : f (e.val.symm z) ∈ d.val.source) :
    ContDiffAt ℂ ω (d.val ∘ f ∘ e.val.symm) z := by
  have he' := subset_maximalAtlas (I := J(m)) (n := ω) e.property
  have hd' := subset_maximalAtlas (I := J(n)) (n := ω) d.property
  exact contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas hd' hd).comp z
    ((f.contMDiff _).comp z (contMDiffAt_symm_of_mem_maximalAtlas he' hz)))


omit [IsManifold J(m) ω Y] [IsManifold J(n) ω X] in
private theorem chart_neighborhood (x : Y) :
    ∃ (e : Chart m Y) (d : Chart n X) (B : Set V(m)), IsOpen B ∧ IsPreconnected B ∧
      (∀ z ∈ B, z ∈ e.val.target ∧ f (e.val.symm z) ∈ d.val.source) ∧
      ∀ᶠ y in 𝓝 x, y ∈ e.val.source ∧ e.val y ∈ B := by
  let e := achart V(m) x
  let d := achart V(n) (f x)
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hd : f (e.val.symm (e.val x)) ∈ d.val.source := by
    rw [e.val.left_inv hx]
    exact mem_chart_source _ _
  have he := e.val.map_source hx
  have h : ∀ᶠ z in 𝓝 (e.val x), z ∈ e.val.target ∧ f (e.val.symm z) ∈ d.val.source :=
    (e.val.open_target.eventually_mem he).and
      ((f.contMDiff.continuous.continuousAt.comp (e.val.continuousAt_symm he)).tendsto.eventually
        (d.val.open_source.eventually_mem hd))
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨e, d, Metric.ball (e.val x) r, Metric.isOpen_ball,
    (convex_ball _ _).isPreconnected, fun _ hz ↦ hB hz, ?_⟩
  exact (e.val.open_source.eventually_mem hx).and
    ((e.val.continuousAt hx).tendsto.eventually
      (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self hr)))

/-- The points of injective differential form an open set. -/
theorem isOpen_injective_mfderiv :
    IsOpen {y | Function.Injective (mfderiv J(m) J(n) f y)} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  obtain ⟨e, d, B, _, _, hB, he⟩ := chart_neighborhood f x
  obtain ⟨hs, hb⟩ := he.self_of_nhds
  let F := d.val ∘ f ∘ e.val.symm
  have hF : ContDiffAt ℂ ω F (e.val x) :=
    contDiffAt_holomorphic_chart f e d (hB _ hb).1 (hB _ hb).2
  have hi : Function.Injective (fderiv ℂ F (e.val x)) := by
    apply (injective_fderiv_chart_iff f e d (hB _ hb).1 (hB _ hb).2).mpr
    rwa [e.val.left_inv hs]
  obtain ⟨L, hL⟩ := (injective_iff_exists_projectedDet_ne_zero _).mp hi
  have hne := (analyticAt_projectedDet_fderiv hF L).continuousAt.eventually_ne hL
  filter_upwards [he, (e.val.continuousAt hs).tendsto.eventually hne] with y hy hh
  have h := (injective_fderiv_chart_iff f e d (hB _ hy.2).1 (hB _ hy.2).2).mp
    ((injective_iff_exists_projectedDet_ne_zero _).mpr ⟨L, hh⟩)
  rw [e.val.left_inv hy.1] at h
  exact h

/-- The closure of the injective locus is open even on a disconnected
source. This gives density separately on every component meeting it. -/
theorem isOpen_closure_injective_mfderiv :
    IsOpen (closure {y | Function.Injective (mfderiv J(m) J(n) f y)}) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  obtain ⟨e, d, B, ho, hc, hB, he⟩ := chart_neighborhood f x
  obtain ⟨y, hy, hs, hb⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually he).exists
  let F := d.val ∘ f ∘ e.val.symm
  have hF : ∀ z ∈ B, ContDiffAt ℂ ω F z :=
    fun z hz ↦ contDiffAt_holomorphic_chart f e d (hB z hz).1 (hB z hz).2
  have hi : Function.Injective (fderiv ℂ F (e.val y)) := by
    apply (injective_fderiv_chart_iff f e d (hB _ hb).1 (hB _ hb).2).mpr
    rwa [e.val.left_inv hs]
  filter_upwards [he] with t ht
  have hf := mem_closure_iff_frequently.mp (mem_closure_injective_fderiv hc hF hb hi ht.2)
  have hT := (e.val.continuousAt_symm (hB _ ht.2).1).tendsto
  rw [e.val.left_inv ht.1] at hT
  refine mem_closure_iff_frequently.mpr (hT.frequently ?_)
  exact (hf.and_eventually (ho.eventually_mem ht.2)).mono fun z hz ↦
    (injective_fderiv_chart_iff f e d (hB z hz.2).1 (hB z hz.2).2).mp hz.1

/-- A holomorphic map on a connected source is generically immersive
as soon as its differential is injective at a single point. -/
theorem dense_injective_mfderiv [PreconnectedSpace Y]
    {y : Y} (hy : Function.Injective (mfderiv J(m) J(n) f y)) :
    Dense {z | Function.Injective (mfderiv J(m) J(n) f z)} := by
  apply dense_iff_closure_eq.mpr
  exact IsClopen.eq_univ ⟨isClosed_closure, isOpen_closure_injective_mfderiv f⟩
    ⟨y, subset_closure hy⟩

end KAWA.CT
