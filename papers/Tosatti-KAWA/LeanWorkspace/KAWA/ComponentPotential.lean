module

public import LeanWorkspace.KAWA.ExactForms
public import LeanWorkspace.KAWA.PositiveForms
import LeanWorkspace.KAWA.VolumeRicci
import LeanWorkspace.KAWA.Pluriharmonic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic.FinCases

/-!
# Reduction of potential existence in KAWA Lemma 2.1 to connected manifolds

The open submanifold uses Mathlib's restricted preferred charts. Restricting
the primitive in these same charts establishes ordinary exactness. Potentials
are chosen once per clopen connected component, so no normalization of their
additive constants is required on overlaps.
-/

public section
namespace KAWA
open Filter Set IsManifold TopologicalSpace
open scoped Topology ContDiff Manifold

universe u

local notation "V(" m ")" => (Fin m → ℂ)

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
  {w a : ↥(closedForms n X)}

section Restrict

variable {U : Opens X} [hU : Nonempty U]

/-- Select an ambient chart exhibiting a given chart of the open subset. -/
private noncomputable def ambientChart (e : Chart n U) : Chart n X :=
  let x := (Opens.chart_eq hU e.property).choose
  ⟨chartAt V(n) x.val, chart_mem_atlas _ x.val⟩

private theorem ambientChart_eq (e : Chart n U) :
    e.val = (ambientChart e).val.subtypeRestr hU :=
  (Opens.chart_eq hU e.property).choose_spec

private theorem ambientChart_apply (e : Chart n U) (x : U) :
    e.val x = (ambientChart e).val x.val := by
  rw [ambientChart_eq e]
  rfl

private theorem ambientChart_target (e : Chart n U) {z : V(n)} (hz : z ∈ e.val.target) :
    z ∈ (ambientChart e).val.target := by
  rw [ambientChart_eq e] at hz
  exact (ambientChart e).val.subtypeRestr_target_subset hU hz

private theorem ambientChart_inv (e : Chart n U) {z : V(n)} (hz : z ∈ e.val.target) :
    (e.val.symm z).val = (ambientChart e).val.symm z := by
  rw [ambientChart_eq e] at hz ⊢
  exact (ambientChart e).val.subtypeRestr_symm_apply hU hz

private theorem ambientChart_overlap (e f : Chart n U) {z : V(n)}
    (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) :
    (ambientChart e).val.symm z ∈ (ambientChart f).val.source ∧
    f.val (e.val.symm z) = (ambientChart f).val ((ambientChart e).val.symm z) ∧
    fderiv ℂ (f.val ∘ e.val.symm) z =
      fderiv ℂ ((ambientChart f).val ∘ (ambientChart e).val.symm) z := by
  have he : f.val ∘ e.val.symm =ᶠ[𝓝 z] (ambientChart f).val ∘ (ambientChart e).val.symm := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    rw [Function.comp_apply, Function.comp_apply, ambientChart_apply, ambientChart_inv e hy]
  refine ⟨?_, he.eq_of_nhds, he.fderiv_eq⟩
  rw [← ambientChart_inv e hz]
  rw [ambientChart_eq f, OpenPartialHomeomorph.subtypeRestr_source] at hx
  exact hx

private noncomputable def restrictedData {B : Type*} [Zero B]
    (b : Chart n X → V(n) → B) (e : Chart n U) (z : V(n)) : B := by
  classical
  exact if z ∈ e.val.target then b (ambientChart e) z else 0

private theorem restrictedData_eq {B : Type*} [Zero B]
    (b : Chart n X → V(n) → B) (e : Chart n U) {z : V(n)} (hz : z ∈ e.val.target) :
    restrictedData b e =ᶠ[𝓝 z] b (ambientChart e) := by
  filter_upwards [e.val.open_target.eventually_mem hz] with y hy
  simp only [restrictedData, ite_eq_left hy]

private theorem restrictedClosed (α : ↥(closedForms n X)) :
    restrictedData α.val ∈ closedForms n U := by
  refine ⟨?_, ?_, ?_⟩
  · intro e z hz
    simp only [restrictedData, ite_eq_right hz]
  · intro e z hz
    have he := restrictedData_eq α.val e hz
    obtain ⟨hs,hd,hA⟩ := α.property.2.1 _ _ (ambientChart_target e hz)
    refine ⟨hs.congr_of_eventuallyEq he, he.extDeriv_eq.trans hd, ?_⟩
    rw [he.eq_of_nhds]
    exact hA
  · intro e f z hz hx v u
    obtain ⟨hx',hy,hd⟩ := ambientChart_overlap e f hz hx
    rw [(restrictedData_eq α.val e hz).eq_of_nhds,
      (restrictedData_eq α.val f (f.val.map_source hx)).eq_of_nhds, hy, hd]
    exact α.property.2.2 _ _ _ (ambientChart_target e hz) hx' v u

private theorem restrictedOne (β : ↥(smoothOneForms n X)) :
    restrictedData β.val ∈ smoothOneForms n U := by
  refine ⟨?_, ?_, ?_⟩
  · intro e z hz
    simp only [restrictedData, ite_eq_right hz]
  · intro e z hz
    exact (β.property.2.1 _ _ (ambientChart_target e hz)).congr_of_eventuallyEq
      (restrictedData_eq β.val e hz)
  · intro e f z hz hx v
    obtain ⟨hx',hy,hd⟩ := ambientChart_overlap e f hz hx
    rw [(restrictedData_eq β.val e hz).eq_of_nhds,
      (restrictedData_eq β.val f (f.val.map_source hx)).eq_of_nhds, hy, hd]
    exact β.property.2.2 _ _ _ (ambientChart_target e hz) hx' v

end Restrict

variable [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]

/-- Restrict both the background metric and the exact form to a compact
open submanifold. The given primitive restricts as a smooth one-form. -/
theorem exists_kahler_exact_restriction (U : Opens X) [hU : Nonempty U] [CompactSpace U]
    (hw : IsKahler w) (ha : IsExactForm a) :
    ∃ w' a' : ↥(closedForms n U), IsKahler w' ∧ IsExactForm a' ∧
      ∀ e : Chart n U, ∃ f : Chart n X, e.val = f.val.subtypeRestr hU ∧
        ∀ z ∈ e.val.target, w'.val e z = w.val f z ∧ a'.val e z = a.val f z := by
  refine ⟨⟨_, restrictedClosed w⟩, ⟨_, restrictedClosed a⟩, ?_, ?_, ?_⟩
  · intro e z hz v hv
    change 0 < restrictedData w.val e z _
    rw [(restrictedData_eq w.val e hz).eq_of_nhds]
    exact hw _ _ (ambientChart_target e hz) v hv
  · obtain ⟨β,hβ⟩ := ha
    refine ⟨⟨_, restrictedOne β⟩, ?_⟩
    intro e z hz
    exact (restrictedData_eq a.val e hz).eq_of_nhds.trans
      ((hβ _ _ (ambientChart_target e hz)).trans (restrictedData_eq β.val e hz).extDeriv_eq.symm)
  · intro e
    exact ⟨ambientChart e, ambientChart_eq e, fun _ hz ↦
      ⟨(restrictedData_eq w.val e hz).eq_of_nhds, (restrictedData_eq a.val e hz).eq_of_nhds⟩⟩

/-- A point has one ambient chart certifying both smoothness and the
potential equation. Both requirements depend only on the germ of F. -/
private def ChartPotentialAt (a : ↥(closedForms n X)) (F : X → ℝ) (x : X) : Prop :=
  ∃ e : Chart n X, x ∈ e.val.source ∧ ContDiffAt ℝ ∞ (F ∘ e.val.symm) (e.val x) ∧
    extDeriv (dC (Fin n) ∘ fderiv ℝ (F ∘ e.val.symm)) (e.val x) = a.val e (e.val x)

omit [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X] in
private theorem ChartPotentialAt.congr {F G : X → ℝ} {x : X}
    (h : ChartPotentialAt a F x) (he : G =ᶠ[𝓝 x] F) : ChartPotentialAt a G x := by
  obtain ⟨e,hx,hs,hd⟩ := h
  have he' : G ∘ e.val.symm =ᶠ[𝓝 (e.val x)] F ∘ e.val.symm := by
    have ht := (e.val.continuousAt_symm (e.val.map_source hx)).tendsto
    rw [e.val.left_inv hx] at ht
    exact ht.eventually he
  exact ⟨e,hx,hs.congr_of_eventuallyEq he',
    ((he'.fderiv (𝕜 := ℝ)).fun_comp (dC (Fin n))).extDeriv_eq.trans hd⟩

omit [T2Space X] [CompactSpace X] in
private theorem global_of_chart_potentials (F : X → ℝ) (h : ∀ x, ChartPotentialAt a F x) :
    ∃ φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯, ddC n X φ = a := by
  have hs : ContMDiff 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ F := by
    let : IsManifold 𝓘(ℝ, V(n)) ∞ X := real_smooth_manifold
    intro x
    obtain ⟨e,hx,hd,_⟩ := h x
    have he := subset_maximalAtlas (I := 𝓘(ℝ, V(n))) (n := ∞) e.property
    have hc := contMDiffAt_iff_contDiffAt.mpr hd
    apply (hc.comp x (contMDiffAt_of_mem_maximalAtlas he hx)).congr_of_eventuallyEq
    filter_upwards [e.val.open_source.eventually_mem hx] with y hy
    simp only [Function.comp_apply, e.val.left_inv hy]
  let φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨F, hs⟩
  refine ⟨φ, closedForm_ext ?_⟩
  intro e z hz
  obtain ⟨f,hx,_,hd⟩ := h (e.val.symm z)
  have hlocal : (ddC n X φ).val f (f.val (e.val.symm z)) = a.val f (f.val (e.val.symm z)) :=
    (ddC_apply φ f (f.val.map_source hx)).trans hd
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, (ddC n X φ).property.2.2 e f z hz hx, a.property.2.2 e f z hz hx, hlocal]

omit [T2Space X] [CompactSpace X] in
private theorem chart_potential_of_restriction
    {U : Opens X} [hU : Nonempty U] {a' : ↥(closedForms n U)}
    (hr : ∀ e : Chart n U, ∃ f : Chart n X, e.val = f.val.subtypeRestr hU ∧
      ∀ z ∈ e.val.target, a'.val e z = a.val f z)
    (φ : C^∞⟮𝓘(ℝ, V(n)), U; 𝓘(ℝ, ℝ), ℝ⟯) (hφ : ddC n U φ = a') :
    ∃ F : X → ℝ, ∀ x ∈ U, ChartPotentialAt a F x := by
  let F : X → ℝ := Function.extend (Subtype.val : U → X) φ (fun _ ↦ 0)
  refine ⟨F, ?_⟩
  intro x hx
  let y : U := ⟨x,hx⟩
  let e : Chart n U := ⟨chartAt V(n) y, chart_mem_atlas _ _⟩
  have hy : y ∈ e.val.source := mem_chart_source _ _
  obtain ⟨f,hef,ha⟩ := hr e
  have hfx : x ∈ f.val.source := by
    rw [hef, OpenPartialHomeomorph.subtypeRestr_source] at hy
    exact hy
  have hxy : e.val y = f.val x := by rw [hef]; rfl
  have hz := e.val.map_source hy
  have he : F ∘ f.val.symm =ᶠ[𝓝 (e.val y)] φ ∘ e.val.symm := by
    filter_upwards [e.val.open_target.eventually_mem hz] with p hp
    have hp' : (e.val.symm p).val = f.val.symm p := by
      rw [hef] at hp ⊢
      exact f.val.subtypeRestr_symm_apply hU hp
    rw [Function.comp_apply, Function.comp_apply, ← hp']
    exact Subtype.val_injective.extend_apply φ (fun _ ↦ 0) _
  refine ⟨f,hfx,?_⟩
  rw [← hxy]
  refine ⟨(smooth_in_chart φ e hz).congr_of_eventuallyEq he, ?_⟩
  rw [((he.fderiv (𝕜 := ℝ)).fun_comp (dC (Fin n))).extDeriv_eq, ← ha _ hz, ← hφ]
  exact (ddC_apply φ e hz).symm

/-- The connected case of the existence assertion in Lemma 2.1 implies
the case of arbitrary compact Kähler manifolds of the same complex
dimension in the same universe. This is an implication between the two
existence statements, with no assumption of connectedness on X. -/
theorem exists_ddC_of_connected
    (h : ∀ (Y : Type u) [TopologicalSpace Y] [ChartedSpace V(n) Y]
      [IsManifold 𝓘(ℂ, V(n)) ω Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y],
      ∀ w' a' : ↥(closedForms n Y), IsKahler w' → IsExactForm a' →
        ∃ φ : C^∞⟮𝓘(ℝ, V(n)), Y; 𝓘(ℝ, ℝ), ℝ⟯, ddC n Y φ = a')
    (hw : IsKahler w) (ha : IsExactForm a) :
    ∃ φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯, ddC n X φ = a := by
  let : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace V(n) X
  let ι := {s : Set X // IsClopen s ∧ IsConnected s}
  let C : X → ι := fun x ↦ ⟨connectedComponent x,
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩, isConnected_connectedComponent⟩
  have hlocal (s : ι) : ∃ F : X → ℝ, ∀ x ∈ s.val, ChartPotentialAt a F x := by
    let U : Opens X := ⟨s.val, s.property.1.isOpen⟩
    let : CompactSpace U := isCompact_iff_compactSpace.mp s.property.1.isClosed.isCompact
    let : ConnectedSpace U := isConnected_iff_connectedSpace.mp s.property.2
    obtain ⟨w',a',hw',ha',hr⟩ := exists_kahler_exact_restriction U hw ha
    obtain ⟨φ,hφ⟩ := h U w' a' hw' ha'
    refine chart_potential_of_restriction ?_ φ hφ
    intro e
    obtain ⟨f,he,hf⟩ := hr e
    exact ⟨f,he,fun z hz ↦ (hf z hz).2⟩
  choose F hF using hlocal
  let G := fun x ↦ F (C x) x
  refine global_of_chart_potentials G fun x ↦ ?_
  apply (hF (C x) x mem_connectedComponent).congr
  filter_upwards [isOpen_connectedComponent.mem_nhds (x := x) mem_connectedComponent] with y hy
  have he : C y = C x := Subtype.ext (connectedComponent_eq hy).symm
  exact congrArg (fun i ↦ F i y) he

end KAWA
