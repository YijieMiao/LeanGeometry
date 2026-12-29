module

public import SectionLocalCauchy
public import LeanGeometry.Geometry.Complex.AnalyticOperations
import Mathlib.Analysis.Analytic.IteratedFDeriv
import all LeanGeometry.Geometry.Complex.HolomorphicSubmersion
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Finding regular equations near points of a complex analytic surface subset -/

public section
noncomputable section
namespace KAWA
open Set Filter Metric IsManifold Function
open scoped Manifold Topology ContDiff
set_option maxHeartbeats 650000
set_option maxSynthPendingDepth 8
local notation "V" => (Fin 2 → ℂ)
local notation "L" => (Fin 1 → ℂ)

/-- If every analytic equation vanishing on a set has zero first derivative
there, apply the same fact to successive directional derivatives. -/
private theorem equation_flat {D A : Set V} (hs : A ⊆ D)
    (hd : ∀ g : V → ℂ, AnalyticOnNhd ℂ g D → (∀ y ∈ A, g y = 0) →
      ∀ y ∈ A, fderiv ℂ g y = 0)
    {x : V} (hx : x ∈ A) {f : V → ℂ} (ha : AnalyticOnNhd ℂ f D)
    (hf : ∀ y ∈ A, f y = 0) : f =ᶠ[𝓝 x] 0 := by
  have ht (n : ℕ) (g : V → ℂ) (hg : AnalyticOnNhd ℂ g D) (hz : ∀ y ∈ A, g y = 0)
      (v : Fin n → V) : iteratedFDeriv ℂ n g x v = 0 := by
    induction n generalizing g with
    | zero =>
      exact (iteratedFDeriv_zero_apply v).trans (hz x hx)
    | succ n ih =>
      let l := ContinuousLinearMap.apply ℂ ℂ (v (Fin.last n))
      have hh : AnalyticOnNhd ℂ (l ∘ fderiv ℂ g) D :=
        fun y hy ↦ (l.analyticAt _).comp (hg y hy).fderiv
      have h := ih _ hh (fun y hy ↦ by rw [comp_apply,hd _ hg hz y hy,map_zero]) (Fin.init v)
      rw [l.iteratedFDeriv_comp_left ((hg x (hs hx)).fderiv.contDiffAt (n := ω))
        (by simp)] at h
      rw [iteratedFDeriv_succ_apply_right]
      exact h
  obtain ⟨p,r,hp⟩ := ha x (hs hx)
  filter_upwards [hp.eventually_hasSum_sub] with y hy
  have h (n : ℕ) : p n (fun _ ↦ y - x) = 0 := by
    have h' := ht n f ha hf (fun _ ↦ y - x)
    rw [hp.iteratedFDeriv_eq_sum_of_completeSpace,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul] at h'
    exact (mul_eq_zero.mp h').resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  change f y = (0 : ℂ)
  simp only [h] at hy
  exact hy.unique hasSum_zero

private theorem regular_equation_or_interior {D A : Set V} (ho : IsOpen D)
    (hs : A ⊆ D) (hne : A.Nonempty)
    {N : ℕ} {f : Fin N → V → ℂ} (hf : ∀ i, AnalyticOnNhd ℂ (f i) D)
    (he : ∀ y ∈ D, y ∈ A ↔ ∀ i, f i y = 0) :
    (interior A).Nonempty ∨ ∃ (g : V → ℂ) (x : V), x ∈ A ∧ AnalyticAt ℂ g x ∧
      (∀ y ∈ A, g y = 0) ∧ fderiv ℂ g x ≠ 0 := by
  by_cases hd : ∀ g : V → ℂ, AnalyticOnNhd ℂ g D → (∀ y ∈ A, g y = 0) →
      ∀ y ∈ A, fderiv ℂ g y = 0
  · obtain ⟨x,hx⟩ := hne
    have h (i : Fin N) : ∀ᶠ y in 𝓝 x, f i y = 0 :=
      equation_flat hs hd hx (hf i) (fun y hy ↦ (he y (hs hy)).mp hy i)
    refine Or.inl ⟨x,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [ho.mem_nhds (hs hx),eventually_all.mpr h] with y hy hy'
    exact (he y hy).mpr hy'
  push Not at hd
  obtain ⟨g,hg,hz,x,hx,hd⟩ := hd
  exact Or.inr ⟨g,x,hx,hg x (hs hx),hz,hd⟩

private theorem flatten_equation {g : V → ℂ} {x : V} (hg : AnalyticAt ℂ g x)
    (hne : fderiv ℂ g x ≠ 0) :
    ∃ e : OpenPartialHomeomorph V V, x ∈ e.source ∧ ContDiffOn ℂ ω e e.source ∧
      ContDiffOn ℂ ω e.symm e.target ∧ ∀ u, e u 1 = g u := by
  let D : V →L[ℂ] L := ContinuousLinearMap.pi fun _ ↦ fderiv ℂ g x
  have hD : Surjective D := by
    obtain ⟨v,hv⟩ : ∃ v, fderiv ℂ g x v ≠ 0 := by
      by_contra! h
      exact hne (ContinuousLinearMap.ext h)
    intro w
    refine ⟨(w 0 / fderiv ℂ g x v) • v,?_⟩
    ext i : 1
    fin_cases i
    change fderiv ℂ g x (_ • v) = w 0
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]
  obtain ⟨_,J,hJ⟩ := split_surjection D hD
  let P : (L × L) ≃ₗ[ℂ] V :=
    { toFun := fun u ↦ ![u.2 0,u.1 0]
      invFun := fun v ↦ (![v 1],![v 0])
      map_add' := by intro a b; ext i : 1; fin_cases i <;> rfl
      map_smul' := by intro c a; ext i : 1; fin_cases i <;> rfl
      left_inv := by intro u; apply Prod.ext <;> ext i : 1 <;> fin_cases i <;> rfl
      right_inv := by intro v; ext i : 1; fin_cases i <;> rfl }
  let A := J.trans P.toContinuousLinearEquiv
  let S : V →L[ℂ] ℂ := (ContinuousLinearMap.proj (0 : Fin 1)).comp
    ((ContinuousLinearMap.snd ℂ L L).comp J.toContinuousLinearMap)
  let F : V → V := fun z ↦ ![S z,g z]
  have hF : ContDiffAt ℂ ω F x := by
    refine contDiffAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact S.contDiff.contDiffAt
    exact hg.contDiffAt
  have hl : HasFDerivAt F A.toContinuousLinearMap x := by
    refine hasFDerivAt_pi'.mpr fun i ↦ ?_
    fin_cases i
    · exact S.hasFDerivAt
    have he : (ContinuousLinearMap.proj (1 : Fin 2)).comp A.toContinuousLinearMap =
        fderiv ℂ g x := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      exact congrFun (hJ v) 0
    change HasFDerivAt g ((ContinuousLinearMap.proj (1 : Fin 2)).comp A.toContinuousLinearMap) x
    rw [he]
    exact hg.differentiableAt.hasFDerivAt
  obtain ⟨e,hx,he,ha,hi⟩ := local_analytic_inverse hF hl
  refine ⟨e,hx,ha,hi,?_⟩
  intro u
  rw [he]
  rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X]
  [IsManifold 𝓘(ℂ, V) ω X] [T2Space X] [CompactSpace X] {A W : Set X}

private theorem weak_surface_patch (ha : IsAnalyticSubvariety V A) (ho : IsOpen W)
    (hne : (A ∩ W).Nonempty) :
    ∃ (e : OpenPartialHomeomorph X V) (x : X), e ∈ maximalAtlas 𝓘(ℂ,V) ω X ∧
      x ∈ e.source ∧ x ∈ A ∧ e.source ⊆ W ∧
      (e.source ⊆ A ∨ ∀ y ∈ e.source, y ∈ A → e y 1 = 0) := by
  obtain ⟨x,hx,hxw⟩ := hne
  obtain ⟨U,hu,hxu,N,_,f,hf,he⟩ := ha.local_equations x
  let c := chartAt V x
  have hcx : x ∈ c.source := mem_chart_source _ _
  have hc : c ∈ maximalAtlas 𝓘(ℂ,V) ω X := chart_mem_maximalAtlas _
  let D := c.target ∩ c.symm ⁻¹' (U ∩ W)
  have hD : IsOpen D := c.symm.continuousOn.isOpen_inter_preimage c.open_target (hu.inter ho)
  let B := D ∩ c.symm ⁻¹' A
  have hb : B.Nonempty := by
    refine ⟨c x,⟨c.map_source hcx,?_⟩,?_⟩
    · change c.symm (c x) ∈ U ∩ W
      rw [c.left_inv hcx]
      exact ⟨hxu,hxw⟩
    change c.symm (c x) ∈ A
    rw [c.left_inv hcx]
    exact hx
  have hd (i : Fin N) : AnalyticOnNhd ℂ (f i ∘ c.symm) D := by
    have hsym : MDifferentiableOn 𝓘(ℂ,V) 𝓘(ℂ,V) c.symm D :=
      fun u hu ↦ ((contMDiffAt_symm_of_mem_maximalAtlas hc hu.1).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt
    have h := (hf i).comp hsym (fun _ hz ↦ hz.2.1)
    exact fun _ hz ↦ analyticAt_of_differentiableOn_surface h.differentiableOn (hD.mem_nhds hz)
  have he' : ∀ y ∈ D, y ∈ B ↔ ∀ i, (f i ∘ c.symm) y = 0 :=
    fun y hy ↦ ⟨fun h ↦ (he _ hy.2.1).mp h.2,fun h ↦ ⟨hy,(he _ hy.2.1).mpr h⟩⟩
  rcases regular_equation_or_interior hD inter_subset_left hb hd he' with
    ⟨z,hz⟩ | ⟨g,z,hz,hg,hgB,hg'⟩
  · have h := interior_subset hz
    have hc' : c.symm z ∈ c.source := c.map_target h.1.1
    let O := c ⁻¹' interior B
    have hO : c.symm z ∈ interior O := by
      have hz' : c (c.symm z) ∈ interior B := by rwa [c.right_inv h.1.1]
      exact mem_interior_iff_mem_nhds.mpr
        ((c.continuousAt hc').preimage_mem_nhds (isOpen_interior.mem_nhds hz'))
    have hsub (y : X) (hy : y ∈ (c.restr O).source) : y ∈ W ∧ y ∈ A := by
      have hB : c y ∈ B := interior_subset (show c y ∈ interior B from interior_subset (s := O) hy.2)
      have heq : c.symm (c y) ∈ W ∧ c.symm (c y) ∈ A := ⟨hB.1.2.2,hB.2⟩
      rwa [c.left_inv hy.1] at heq
    exact ⟨c.restr O,c.symm z,analytic_chart_restr hc O,⟨hc',hO⟩,h.2,
      fun y hy ↦ (hsub y hy).1,Or.inl fun y hy ↦ (hsub y hy).2⟩
  obtain ⟨E,hz',hE,hi,hgE⟩ := flatten_equation hg hg'
  let e := (c.trans E).restr (U ∩ W)
  have hez : c.symm z ∈ e.source := by
    refine ⟨⟨c.map_target hz.1.1,?_⟩,(hu.inter ho).interior_eq.symm ▸ hz.1.2⟩
    change c (c.symm z) ∈ E.source
    rwa [c.right_inv hz.1.1]
  refine ⟨e,c.symm z,analytic_chart_restr (analytic_chart_trans hc hE hi) _,hez,hz.2,
    fun _ hy ↦ (interior_subset hy.2).2,Or.inr ?_⟩
  intro y hy hya
  change E (c y) 1 = 0
  rw [hgE]
  apply hgB
  have hcy := c.left_inv hy.1.1
  exact ⟨⟨c.map_source hy.1.1,show c.symm (c y) ∈ U ∩ W by
    rw [hcy]; exact interior_subset hy.2⟩,show c.symm (c y) ∈ A by rwa [hcy]⟩

omit [ChartedSpace V X] [IsManifold 𝓘(ℂ,V) ω X] [CompactSpace X] in
private theorem other_point_of_preconnected {x : X} (hx : x ∈ A) (hp : IsPreconnected A)
    (hn : A.Nontrivial) {D : Set X} (hd : D ∈ 𝓝 x) :
    ∃ y ∈ A, y ∈ D ∧ y ≠ x := by
  obtain ⟨U,hs,ho,hx'⟩ := mem_nhds_iff.mp hd
  obtain ⟨z,hz,hne⟩ := hn.exists_ne x
  have hc : A ⊆ U ∪ ({x} : Set X)ᶜ := by
    intro t _
    by_cases h : t = x
    · exact Or.inl (h.symm ▸ hx')
    exact Or.inr h
  obtain ⟨y,hy,hu,hy'⟩ := hp U _ ho isClosed_singleton.isOpen_compl hc
    ⟨x,hx,hx'⟩ ⟨z,hz,hne⟩
  exact ⟨y,hy,hs hu,hy'⟩

section NoIsolatedPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ω Y] {B : Set Y}

/-- A nontrivial irreducible analytic set has no isolated points. -/
theorem IsIrreducibleAnalyticSubvariety.other_point
    (hb : IsIrreducibleAnalyticSubvariety E B) (hn : B.Nontrivial) {x : Y} (hx : x ∈ B)
    {D : Set Y} (hd : D ∈ 𝓝 x) : ∃ y ∈ B, y ∈ D ∧ y ≠ x :=
  other_point_of_preconnected hx hb.isPreconnected hn hd

/-- This also treats the empty set, permitted by the stated irreducibility criterion. -/
theorem IsIrreducibleAnalyticSubvariety.nontrivial_iff_infinite
    (hb : IsIrreducibleAnalyticSubvariety E B) : B.Nontrivial ↔ B.Infinite := by
  refine ⟨?_,fun hi ↦ hi.nontrivial⟩
  intro hn hfin
  obtain ⟨x,hx⟩ := hn.nonempty
  have ho := (hfin.sdiff (t := {x})).isClosed.isOpen_compl
  obtain ⟨y,hy,hc,hne⟩ := hb.other_point hn hx (ho.mem_nhds
    (show x ∈ (B \ {x})ᶜ from fun h ↦ h.2 (mem_singleton x)))
  exact hc ⟨hy,hne⟩

end NoIsolatedPoint

omit [CompactSpace X] [IsManifold 𝓘(ℂ,V) ω X] in
private theorem equation_on_axis {x : X} (hx : x ∈ A) (hp : IsPreconnected A)
    (hn : A.Nontrivial) {e : OpenPartialHomeomorph X V}
    (he : e ∈ maximalAtlas 𝓘(ℂ,V) ω X) (hx' : x ∈ e.source)
    (hs : ∀ y ∈ e.source, y ∈ A → e y 1 = 0)
    {U : Set X} (hu : IsOpen U) (hxu : x ∈ U) {f : X → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ,V) 𝓘(ℂ,ℂ) f U) (hz : ∀ y ∈ U, y ∈ A → f y = 0) :
    ∀ᶠ y in 𝓝 x, e y 1 = 0 → f y = 0 := by
  let t : ℂ → V := fun z ↦ ![z,0]
  let r := fun y ↦ e y 0
  have hr : ContinuousAt r x := (continuous_apply 0).continuousAt.comp (e.continuousAt hx')
  have ht : Differentiable ℂ t := by
    refine differentiable_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact differentiable_id
    exact differentiable_const _
  have heq (y : X) (hy : e y 1 = 0) : t (r y) = e y := by
    ext i : 1
    fin_cases i
    · rfl
    exact hy.symm
  have htx := heq x (hs x hx' hx)
  let D := t ⁻¹' (e.target ∩ e.symm ⁻¹' U)
  have hd : D ∈ 𝓝 (r x) := by
    apply (e.symm.continuousOn.isOpen_inter_preimage e.open_target hu).preimage ht.continuous |>.mem_nhds
    change t (r x) ∈ e.target ∧ e.symm (t (r x)) ∈ U
    rw [htx,e.left_inv hx']
    exact ⟨e.map_source hx',hxu⟩
  let g := f ∘ e.symm ∘ t
  have hg : AnalyticAt ℂ g (r x) := by
    have hmd : MDifferentiableOn 𝓘(ℂ,ℂ) 𝓘(ℂ,V) (e.symm ∘ t) D := by
      intro z hz'
      exact (((contMDiffAt_symm_of_mem_maximalAtlas he hz'.1).mdifferentiableAt
        (by simp)).comp z (mdifferentiableAt_iff_differentiableAt.mpr
          (ht z))).mdifferentiableWithinAt
    exact ((hf.comp hmd (fun _ h ↦ h.2)).differentiableOn).analyticAt hd
  have hg' : ∀ᶠ z in 𝓝 (r x), g z = 0 := by
    apply hg.eventually_eq_zero_or_eventually_ne_zero.resolve_right
    intro h
    have hh : ∀ᶠ z in 𝓝 (r x), z ≠ r x → g z ≠ 0 := eventually_nhdsWithin_iff.mp h
    obtain ⟨y,hy,⟨⟨hy',hyu⟩,hyz⟩,hyx⟩ := other_point_of_preconnected hx hp hn
      (inter_mem (inter_mem (e.open_source.mem_nhds hx') (hu.mem_nhds hxu))
        (hr.tendsto.eventually hh))
    have ht' := heq y (hs y hy' hy)
    have hne : r y ≠ r x := by
      intro hry
      exact hyx (e.injOn hy' hx' (ht'.symm.trans ((congrArg t hry).trans htx)))
    apply hyz hne
    change f (e.symm (t (r y))) = 0
    rw [ht',e.left_inv hy']
    exact hz y hyu hy
  filter_upwards [e.open_source.mem_nhds hx',hr.tendsto.eventually hg'] with y hy hy'
  intro h
  change f (e.symm (t (r y))) = 0 at hy'
  rwa [heq y h,e.left_inv hy] at hy'

/-- Every open set meeting a nontrivial irreducible analytic subset of a complex
surface contains a regular patch of positive complex dimension. Either the set
contains the whole chart source or it is exactly the coordinate axis there. -/
theorem analytic_surface_patch (hv : IsIrreducibleAnalyticSubvariety V A)
    (hn : A.Nontrivial) (ho : IsOpen W) (hm : (A ∩ W).Nonempty) :
    ∃ (e : OpenPartialHomeomorph X V) (x : X), e ∈ maximalAtlas 𝓘(ℂ,V) ω X ∧
      x ∈ e.source ∧ x ∈ A ∧ e.source ⊆ W ∧
      (e.source ⊆ A ∨ ∀ y ∈ e.source, y ∈ A ↔ e y 1 = 0) := by
  obtain ⟨e,x,he,hx,hv',hw,h⟩ := weak_surface_patch hv.analytic ho hm
  rcases h with h | h
  · exact ⟨e,x,he,hx,hv',hw,Or.inl h⟩
  obtain ⟨U,hu,hxu,N,_,f,hf,hV⟩ := hv.analytic.local_equations x
  have hz (i : Fin N) : ∀ᶠ y in 𝓝 x, e y 1 = 0 → f i y = 0 :=
    equation_on_axis hv' hv.isPreconnected hn he hx h hu hxu (hf i)
      (fun y hy hya ↦ (hV y hy).mp hya i)
  let D := U ∩ {y | ∀ i, e y 1 = 0 → f i y = 0}
  have hD : x ∈ interior D :=
    mem_interior_iff_mem_nhds.mpr (inter_mem (hu.mem_nhds hxu) (eventually_all.mpr hz))
  refine ⟨e.restr D,x,analytic_chart_restr he D,⟨hx,hD⟩,hv',fun _ hy ↦ hw hy.1,Or.inr ?_⟩
  intro y hy
  have hyD : y ∈ D := interior_subset hy.2
  exact ⟨h y hy.1,fun hz' ↦ (hV y hyD.1).mpr (fun i ↦ hyD.2 i hz')⟩

end KAWA
