module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Projection
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Local coordinates in Lemma 5.6

We start from a complex analytic map with surjective complex differential.
A linear complement of the kernel and the analytic inverse function theorem
give coordinates in which the map is exactly the first m components.
-/

public section
namespace KAWA

open Set Function Filter IsManifold
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n m : ℕ}

/-- A surjective linear map can be completed to a system of coordinates. -/
private theorem split_surjection (D : V(n) →L[ℂ] V(m)) (hs : Surjective D) :
    m ≤ n ∧ ∃ L : V(n) ≃L[ℂ] (V(m) × V(n - m)), ∀ v, (L v).1 = D v := by
  let d := D.toLinearMap
  have hr : LinearMap.range d = ⊤ := LinearMap.range_eq_top.mpr hs
  have hd := d.finrank_range_add_finrank_ker
  rw [hr, finrank_top, Module.finrank_pi, Fintype.card_fin, Module.finrank_pi,
    Fintype.card_fin] at hd
  obtain ⟨q, hq⟩ := d.ker.exists_isCompl
  let L := LinearMap.equivProdOfSurjectiveOfIsCompl d (d.ker.projectionOnto q hq) hr
    (Submodule.range_projectionOnto hq) (by rw [Submodule.ker_projectionOnto]; exact hq)
  let K : d.ker ≃ₗ[ℂ] V(n - m) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_pi, Fintype.card_fin]; omega)
  exact ⟨by omega, (L.trans ((LinearEquiv.refl ℂ V(m)).prodCongr K)).toContinuousLinearEquiv,
    fun _ ↦ rfl⟩

/-- The coordinate split is taken in the printed order. -/
private theorem split_first_coordinates (h : m ≤ n) :
    ∃ L : V(n) ≃L[ℂ] (V(m) × V(n - m)), ∀ v i, (L v).1 i = v (Fin.castLE h i) := by
  suffices ∀ (r : ℕ) (_ : m + r = n), ∃ L : V(n) ≃L[ℂ] (V(m) × V(r)),
      ∀ v i, (L v).1 i = v (Fin.castLE h i) from this (n - m) (by omega)
  intro r hr
  subst n
  let L : V(m+r) ≃ₗ[ℂ] (V(m) × V(r)) :=
    { (Fin.appendEquiv m r).symm with
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact ⟨L.toContinuousLinearEquiv, fun _ _ ↦ rfl⟩

/-- Restrict the inverse function theorem to where both directions are analytic. -/
private theorem local_analytic_inverse {F : V(n) → V(n)} {p : V(n)}
    (ha : ContDiffAt ℂ ω F p) {D : V(n) ≃L[ℂ] V(n)}
    (hd : HasFDerivAt F D.toContinuousLinearMap p) :
    ∃ E : OpenPartialHomeomorph V(n) V(n), p ∈ E.source ∧ (E : V(n) → V(n)) = F ∧
      ContDiffOn ℂ ω E E.source ∧ ContDiffOn ℂ ω E.symm E.target := by
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let e := ha.toOpenPartialHomeomorph F hd hn
  have he : p ∈ e.source := ha.mem_toOpenPartialHomeomorph_source hd hn
  have hi : ContDiffAt ℂ ω e.symm (e p) := ha.to_localInverse hd hn
  let U := {u | ContDiffAt ℂ ω e u ∧ ContDiffAt ℂ ω e.symm (e u)}
  have hu : U ∈ 𝓝 p := (ha.eventually (by simp)).and
    ((e.continuousAt he).tendsto.eventually (hi.eventually (by simp)))
  refine ⟨e.restr U, ⟨he, mem_interior_iff_mem_nhds.mpr hu⟩, rfl, ?_, ?_⟩
  · intro u hu'
    exact (show u ∈ U from interior_subset hu'.2).1.contDiffWithinAt
  · intro v hv
    have h := (show e.symm v ∈ U from interior_subset hv.2).2
    rw [e.right_inv hv.1] at h
    exact h.contDiffWithinAt

/-- In local model spaces, complete F by the vertical part of its derivative. -/
private theorem euclidean_submersion_chart {F : V(n) → V(m)} {p : V(n)}
    (ha : ContDiffAt ℂ ω F p) (hs : Surjective (fderiv ℂ F p)) :
    ∃ (h : m ≤ n) (e : OpenPartialHomeomorph V(n) V(n)),
      p ∈ e.source ∧ ContDiffOn ℂ ω e e.source ∧ ContDiffOn ℂ ω e.symm e.target ∧
      ∀ u i, F u i = e u (Fin.castLE h i) := by
  obtain ⟨h, L, hL⟩ := split_surjection _ hs
  obtain ⟨P, hP⟩ := split_first_coordinates h
  let R := (ContinuousLinearMap.snd ℂ V(m) V(n - m)).comp L.toContinuousLinearMap
  let Q := fun u ↦ (F u, R u)
  have hQ : HasFDerivAt Q L.toContinuousLinearMap p := by
    have hD : (fderiv ℂ F p).prod R = L.toContinuousLinearMap := by
      refine ContinuousLinearMap.ext fun u ↦ Prod.ext (hL u).symm rfl
    rw [← hD]
    exact (ha.differentiableAt (by simp)).hasFDerivAt.prodMk R.hasFDerivAt
  have hF : ContDiffAt ℂ ω (P.symm ∘ Q) p :=
    P.symm.contDiff.contDiffAt.comp p (ha.prodMk R.contDiff.contDiffAt)
  have hD : HasFDerivAt (P.symm ∘ Q) (L.trans P.symm).toContinuousLinearMap p :=
    P.symm.hasFDerivAt.comp p hQ
  obtain ⟨e, he, heq, hc, hc'⟩ := local_analytic_inverse hF hD
  refine ⟨h, e, he, hc, hc', fun u i ↦ ?_⟩
  rw [heq, Function.comp_apply, ← hP (P.symm (Q u)) i, P.apply_symm_apply]

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace V(n) X] [ChartedSpace V(m) Y] {f : X → Y}

private theorem submersion_in_charts {x : X} (hf : ContMDiffAt I(n) I(m) ω f x)
    (hs : Surjective (mfderiv I(n) I(m) f x)) :
    let F := chartAt V(m) (f x) ∘ f ∘ (chartAt V(n) x).symm
    ContDiffAt ℂ ω F (chartAt V(n) x x) ∧ Surjective (fderiv ℂ F (chartAt V(n) x x)) := by
  intro F
  have ha := (contMDiffAt_iff.mp hf).2
  rw [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at ha
  refine ⟨ha, ?_⟩
  rw [mfderiv, ite_eq_left (hf.mdifferentiableAt (by simp)), modelWithCornersSelf_coe,
    Set.range_id, fderivWithin_univ] at hs
  exact hs

variable [IsManifold I(n) ω X] [IsManifold I(m) ω Y]

private theorem analytic_chart_restr {e : OpenPartialHomeomorph X V(n)}
    (he : e ∈ maximalAtlas I(n) ω X) (U : Set X) :
    e.restr U ∈ maximalAtlas I(n) ω X := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact (contMDiffOn_of_mem_maximalAtlas he).mono fun _ hx ↦ hx.1
  · exact (contMDiffOn_symm_of_mem_maximalAtlas he).mono fun _ hx ↦ hx.1

private theorem analytic_chart_trans {e : OpenPartialHomeomorph X V(n)}
    (he : e ∈ maximalAtlas I(n) ω X) {E : OpenPartialHomeomorph V(n) V(n)}
    (hE : ContDiffOn ℂ ω E E.source) (hi : ContDiffOn ℂ ω E.symm E.target) :
    e.trans E ∈ maximalAtlas I(n) ω X := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact (contMDiffOn_iff_contDiffOn.mpr hE).comp
      ((contMDiffOn_of_mem_maximalAtlas he).mono fun _ hx ↦ hx.1) fun _ hx ↦ hx.2
  · exact (contMDiffOn_symm_of_mem_maximalAtlas he).comp
      ((contMDiffOn_iff_contDiffOn.mpr hi).mono fun _ hx ↦ hx.1) fun _ hx ↦ hx.2

omit [ChartedSpace V(n) X] [ChartedSpace V(m) Y] [IsManifold I(n) ω X]
  [IsManifold I(m) ω Y] in
private theorem open_image_of_projection (h : m ≤ n) (z : OpenPartialHomeomorph X V(n))
    (y : OpenPartialHomeomorph Y V(m)) {U : Set X} (hU : IsOpen U) (hz : U ⊆ z.source)
    (hy : f '' U ⊆ y.source) (he : ∀ p ∈ U, ∀ i, y (f p) i = z p (Fin.castLE h i)) :
    IsOpen (f '' U) := by
  obtain ⟨P,hP⟩ := split_first_coordinates h
  have heq : y '' (f '' U) = Prod.fst '' (P '' (z '' U)) := by
    rw [image_image, image_image, image_image]
    exact image_congr fun p hp ↦ funext fun i ↦ (he p hp i).trans (hP (z p) i).symm
  have ho : IsOpen (y '' (f '' U)) := by
    rw [heq]
    exact isOpenMap_fst _ (P.isOpenMap _ (z.isOpen_image_of_subset_source hU hz))
  have ht : y '' (f '' U) ⊆ y.symm.source := by
    rintro _ ⟨b, hb, rfl⟩
    exact y.map_source (hy hb)
  have hi : y.symm '' (y '' (f '' U)) = f '' U := by
    rw [image_image, image_congr (f := fun p ↦ y.symm (y p)) (g := id) (fun p hp ↦ y.left_inv (hy hp)), image_id]
  exact hi ▸ y.symm.isOpen_image_of_subset_source ho ht

private theorem submersion_chart_with_fixed_target {x : X}
    (hf : ContMDiffAt I(n) I(m) ω f x) (hs : Surjective (mfderiv I(n) I(m) f x)) :
    ∃ (h : m ≤ n) (z : OpenPartialHomeomorph X V(n)),
      x ∈ z.source ∧ z ∈ maximalAtlas I(n) ω X ∧ f '' z.source ⊆ (chartAt V(m) (f x)).source ∧
      ∀ p ∈ z.source, ∀ i : Fin m, chartAt V(m) (f x) (f p) i = z p (Fin.castLE h i) := by
  let a := chartAt V(n) x
  let b := chartAt V(m) (f x)
  have ha : a ∈ maximalAtlas I(n) ω X := chart_mem_maximalAtlas _
  have hb : b ∈ maximalAtlas I(m) ω Y := chart_mem_maximalAtlas _
  have hx : x ∈ a.source := mem_chart_source _ _
  have hfx : f x ∈ b.source := mem_chart_source _ _
  obtain ⟨hF,hD⟩ := submersion_in_charts hf hs
  obtain ⟨h, E, hp, he, hi, hq⟩ := euclidean_submersion_chart hF hD
  let z := (a.trans E).restr (f ⁻¹' b.source)
  have hz : z ∈ maximalAtlas I(n) ω X :=
    analytic_chart_restr (analytic_chart_trans ha he hi) _
  have hzx : x ∈ z.source :=
    ⟨⟨hx,hp⟩, mem_interior_iff_mem_nhds.mpr (hf.continuousAt (b.open_source.mem_nhds hfx))⟩
  have hsub : f '' z.source ⊆ b.source := by
    rintro _ ⟨p, hp', rfl⟩
    exact show p ∈ f ⁻¹' b.source from interior_subset hp'.2
  have hproj : ∀ p ∈ z.source, ∀ i : Fin m, b (f p) i = z p (Fin.castLE h i) := by
    intro p hp' i
    have hv := hq (a p) i
    change b (f (a.symm (a p))) i = z p (Fin.castLE h i) at hv
    rwa [a.left_inv hp'.1.1] at hv
  exact ⟨h, z, hzx, hz, hsub, hproj⟩

/-- The local assertion needs only holomorphicity and surjectivity of the
differential at the chosen point. Both charts belong to the maximal analytic
atlas, and the range chart is defined on exactly the image of U. -/
theorem holomorphic_submersion_coordinates_at {x : X}
    (hf : ContMDiffAt I(n) I(m) ω f x) (hs : Surjective (mfderiv I(n) I(m) f x)) :
    ∃ (h : m ≤ n) (U : Set X) (z : OpenPartialHomeomorph X V(n))
        (y : OpenPartialHomeomorph Y V(m)),
      IsOpen U ∧ x ∈ U ∧ IsOpen (f '' U) ∧ z.source = U ∧ y.source = f '' U ∧
      z ∈ maximalAtlas I(n) ω X ∧ y ∈ maximalAtlas I(m) ω Y ∧
      ∀ p ∈ U, ∀ i : Fin m, y (f p) i = z p (Fin.castLE h i) := by
  obtain ⟨h,z,hzx,hz,hsub,hproj⟩ := submersion_chart_with_fixed_target hf hs
  let b := chartAt V(m) (f x)
  have hb : b ∈ maximalAtlas I(m) ω Y := chart_mem_maximalAtlas _
  have ho := open_image_of_projection h z b z.open_source (Subset.refl _) hsub hproj
  refine ⟨h, z.source, z, b.restr (f '' z.source), z.open_source, hzx, ho, rfl, ?_, hz,
    analytic_chart_restr hb _, hproj⟩
  rw [OpenPartialHomeomorph.restr_source, ho.interior_eq, inter_eq_right.mpr hsub]

/-- KAWA Lemma 5.6, first assertion. No compactness, properness or
connectedness of the fibers is required for these coordinates. -/
theorem holomorphic_submersion_coordinates (hf : ContMDiff I(n) I(m) ω f)
    (hs : ∀ x, Surjective (mfderiv I(n) I(m) f x)) (x : X) :
    ∃ (h : m ≤ n) (U : Set X) (z : OpenPartialHomeomorph X V(n))
        (y : OpenPartialHomeomorph Y V(m)),
      IsOpen U ∧ x ∈ U ∧ IsOpen (f '' U) ∧ z.source = U ∧ y.source = f '' U ∧
      z ∈ maximalAtlas I(n) ω X ∧ y ∈ maximalAtlas I(m) ω Y ∧
      ∀ p ∈ U, ∀ i : Fin m, y (f p) i = z p (Fin.castLE h i) :=
  holomorphic_submersion_coordinates_at (hf x) (hs x)

/-- In particular every open subset of the total space has open image. -/
theorem holomorphic_submersion_isOpenMap (hf : ContMDiff I(n) I(m) ω f)
    (hs : ∀ x, Surjective (mfderiv I(n) I(m) f x)) : IsOpenMap f := by
  intro S hS
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨h,U,z,y,hU,hxU,_,hz,hy,_,_,he⟩ := holomorphic_submersion_coordinates hf hs x
  have ho := open_image_of_projection (f := f) h z y (hS.inter hU)
    (by rw [hz]; exact inter_subset_right)
    (by rw [hy]; exact image_mono inter_subset_right)
    (fun p hp ↦ he p hp.2)
  exact mem_of_superset (ho.mem_nhds (mem_image_of_mem f ⟨hx,hxU⟩))
    (image_mono inter_subset_left)

/-- Compatibility with Mathlib's coordinate definition of submersion,
with the expected complex dimension n − m of the complement. -/
theorem holomorphic_submersion_of_surjective_mfderiv (hf : ContMDiff I(n) I(m) ω f)
    (hs : ∀ x, Surjective (mfderiv I(n) I(m) f x)) :
    ∀ x, Manifold.IsSubmersionAtOfComplement V(n - m) I(n) I(m) ω f x := by
  intro x
  obtain ⟨h,U,z,y,_,hx,_,hz,hy,hz',hy',he⟩ := holomorphic_submersion_coordinates hf hs x
  obtain ⟨P,hP⟩ := split_first_coordinates h
  refine Manifold.IsSubmersionAtOfComplement.mk_of_charts P z y (hz.symm ▸ hx)
    (hy.symm ▸ mem_image_of_mem f hx) hz' hy' ?_ ?_
  · rw [hz,hy]
    exact subset_preimage_image f U
  · intro u hu
    have hu' : u ∈ z.target := hu.2
    change y (f (z.symm u)) = (P u).1
    funext i
    rw [he _ (hz ▸ z.map_target hu') i, z.right_inv hu', hP]

/-- Along a fiber one base chart and one linear split suffice for all product charts. -/
theorem submersion_fiber_charts (hf : ContMDiff I(n) I(m) ω f)
    (hs : ∀ x, Surjective (mfderiv I(n) I(m) f x)) {y : Y} (hy : y ∈ range f) :
    ∃ P : V(n) ≃L[ℂ] (V(m) × V(n - m)),
      ∀ x : {p // f p = y}, ∃ z : OpenPartialHomeomorph X V(n),
        x.val ∈ z.source ∧ z ∈ maximalAtlas I(n) ω X ∧
        ∀ p ∈ z.source, f p ∈ (chartAt V(m) y).source ∧ (P (z p)).1 = chartAt V(m) y (f p) := by
  obtain ⟨p, hp⟩ := hy
  obtain ⟨h,_⟩ := submersion_chart_with_fixed_target (hf p) (hs p)
  obtain ⟨P,hP⟩ := split_first_coordinates h
  refine ⟨P, fun x ↦ ?_⟩
  obtain ⟨_,z,hx,hz,hsub,hproj⟩ := submersion_chart_with_fixed_target (hf x.val) (hs x.val)
  rw [x.property] at hsub hproj
  exact ⟨z, hx, hz, fun u hu ↦ ⟨hsub (mem_image_of_mem f hu),
    funext fun i ↦ (hP (z u) i).trans (hproj u hu i).symm⟩⟩

end KAWA
