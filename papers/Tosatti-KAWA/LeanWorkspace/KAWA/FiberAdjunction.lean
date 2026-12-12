module

public import LeanWorkspace.KAWA.CanonicalLine
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Canonical bundle of a holomorphic submersion fiber, KAWA Lemma 5.6

A holomorphic isomorphism of line bundles is a family of complex linear
isomorphisms whose scalar matrices in local holomorphic frames are holomorphic.
We check this for the map and for its inverse in every pair of coordinate
frames from the maximal analytic atlases. The ambient fiber at q is taken
directly at the image of q under the inclusion.
-/

public section
namespace KAWA
open Set Function Filter IsManifold
open scoped Manifold ContDiff Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace V(n) X] [ChartedSpace V(m) Y]

section Frame
variable [IsManifold I(n) ω X] [IsManifold I(m) ω Y]

/-- Expressing a frame-preserving map in any other two frames requires
one transition multiplier from each of the two lines. -/
private theorem coefficient_of_frame_map {a b : OpenPartialHomeomorph X V(n)}
    {u v : OpenPartialHomeomorph Y V(m)} {p : X} {q : Y}
    (ha : a ∈ maximalAtlas I(n) ω X) (hb : b ∈ maximalAtlas I(n) ω X)
    (hu : u ∈ maximalAtlas I(m) ω Y) (hv : v ∈ maximalAtlas I(m) ω Y)
    (hx : p ∈ a.source) (hx' : p ∈ b.source) (hy : q ∈ u.source) (hy' : q ∈ v.source)
    (L : CanonicalLine n X p ≃ₗ[ℂ] CanonicalLine m Y q)
    (hL : L (canonicalFrame a p) = canonicalFrame u q) :
    canonicalCoeff v q (L (canonicalFrame b p)) =
      canonicalTransition a b p * canonicalTransition v u q := by
  have he := (canonicalCoordinates ha hx).symm_apply_apply (canonicalFrame b p)
  rw [canonicalCoordinates_symm_apply, canonicalCoordinates_apply,
    canonicalCoeff_frame ha hb hx hx'] at he
  rw [← he, map_smul, hL, ← canonicalCoordinates_apply hv hy', map_smul,
    canonicalCoordinates_apply, canonicalCoeff_frame hv hu hy' hy, smul_eq_mul]

end Frame

variable {f : X → Y} {y : Y}
local notation "Fib(" a "," b ")" => {p // a p = b}

section Adapted
variable [ChartedSpace V(d) Fib(f,y)] {P : V(n) ≃L[ℂ] (V(m) × V(d))}
  {a : OpenPartialHomeomorph X V(n)} {u : OpenPartialHomeomorph Fib(f,y) V(d)}

/-- In product coordinates the fiber inclusion is t ↦ (y,t). -/
private theorem analytic_slice_inclusion (h : IsFiberSlice f y P a u)
    (hu : u ∈ maximalAtlas I(d) ω Fib(f,y)) (p : Fib(f,y)) (hp : p ∈ u.source) :
    ContMDiffAt I(d) I(n) ω (Subtype.val : Fib(f,y) → X) p := by
  have hx := (h.2.2.1 p).mp hp
  rw [contMDiffAt_iff_of_mem_maximalAtlas hu h.1 hp hx]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  apply ContDiffAt.contDiffWithinAt
  have hi : ContDiffAt ℂ ω (fun t : V(d) ↦ P.symm (chartAt V(m) y y,t)) (u p) :=
    P.symm.contDiff.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  apply hi.congr_of_eventuallyEq
  filter_upwards [u.open_target.eventually_mem (u.map_source hp)] with t ht
  change a (u.symm t).val = P.symm (chartAt V(m) y y,t)
  have ht' := fiber_slice_value h (u.map_target ht)
  rw [u.right_inv ht] at ht'
  rw [← ht', P.symm_apply_apply]

variable [IsManifold I(n) ω X] [IsManifold I(d) ω Fib(f,y)]

/-- Identify frames in adapted coordinates, allocating a different
adapted chart at each point. Equality of determinants proves that the
identification respects every other adapted chart on the overlap. -/
private theorem identify_adapted_frames (z : Fib(f,y) → OpenPartialHomeomorph X V(n))
    (v : Fib(f,y) → OpenPartialHomeomorph Fib(f,y) V(d))
    (hs : ∀ p, p ∈ (v p).source ∧ IsFiberSlice f y P (z p) (v p))
    (hv : ∀ p, v p ∈ maximalAtlas I(d) ω Fib(f,y)) :
    ∃ L : ∀ p : Fib(f,y), CanonicalLine d Fib(f,y) p ≃ₗ[ℂ] CanonicalLine n X p.val,
      ∀ p q : Fib(f,y), q ∈ (v p).source → L q (canonicalFrame (v p) q) = canonicalFrame (z p) q.val := by
  have hz (p : Fib(f,y)) := (hs p).2.1
  have hx (p : Fib(f,y)) := ((hs p).2.2.2.1 p).mp (hs p).1
  let L (q : Fib(f,y)) := (canonicalCoordinates (hv q) (hs q).1).trans
    (canonicalCoordinates (hz q) (hx q)).symm
  refine ⟨L, fun p q hq ↦ ?_⟩
  apply (canonicalCoordinates (hz q) (hx q)).injective
  unfold L
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    canonicalCoordinates_apply, canonicalCoordinates_apply,
    canonicalCoeff_frame (hv q) (hv p) (hs q).1 hq,
    canonicalCoeff_frame (hz q) (hz p) (hx q) (((hs p).2.2.2.1 q).mp hq)]
  exact (fiber_transition_det (hs q).2 (hs p).2 (hs q).1 hq).symm

private theorem adapted_iso_analytic (z : Fib(f,y) → OpenPartialHomeomorph X V(n))
    (v : Fib(f,y) → OpenPartialHomeomorph Fib(f,y) V(d))
    (hs : ∀ p, p ∈ (v p).source ∧ IsFiberSlice f y P (z p) (v p))
    (hv : ∀ p, v p ∈ maximalAtlas I(d) ω Fib(f,y))
    (L : ∀ p : Fib(f,y), CanonicalLine d Fib(f,y) p ≃ₗ[ℂ] CanonicalLine n X p.val)
    (hL : ∀ p q : Fib(f,y), q ∈ (v p).source →
      L q (canonicalFrame (v p) q) = canonicalFrame (z p) q.val)
    (ha : a ∈ maximalAtlas I(n) ω X) (hu : u ∈ maximalAtlas I(d) ω Fib(f,y))
    {p : Fib(f,y)} (hp : p ∈ u.source) (hp' : p.val ∈ a.source) :
    ContMDiffAt I(d) 𝓘(ℂ, ℂ) ω
        (fun q : Fib(f,y) ↦ canonicalCoeff a q.val (L q (canonicalFrame u q))) p ∧
    ContMDiffAt I(d) 𝓘(ℂ, ℂ) ω
        (fun q : Fib(f,y) ↦ canonicalCoeff u q ((L q).symm (canonicalFrame a q.val))) p := by
  have hz := (hs p).2.1
  have hx := ((hs p).2.2.2.1 p).mp (hs p).1
  have hi := analytic_slice_inclusion (hs p).2 (hv p) p (hs p).1
  have hn : ∀ᶠ q : Fib(f,y) in 𝓝 p,
      q ∈ (v p).source ∧ q ∈ u.source ∧ q.val ∈ a.source :=
    ((v p).open_source.eventually_mem (hs p).1).and ((u.open_source.eventually_mem hp).and
      (continuous_subtype_val.continuousAt.tendsto.eventually (a.open_source.eventually_mem hp')))
  have hmul : ContDiff ℂ ω (fun v : ℂ × ℂ ↦ v.1 * v.2) := contDiff_fst.mul contDiff_snd
  constructor
  · have h1 := canonicalTransition_analytic (hv p) hu (hs p).1 hp
    have h2 := (canonicalTransition_analytic ha hz hp' hx).comp p hi
    apply (hmul.contDiffAt.comp_contMDiffAt (h1.prodMk_space h2)).congr_of_eventuallyEq
    filter_upwards [hn] with q hq
    exact coefficient_of_frame_map (hv p) hu hz ha hq.1 hq.2.1
      (((hs p).2.2.2.1 q).mp hq.1) hq.2.2 _ (hL p q hq.1)
  · have h1 := (canonicalTransition_analytic hz ha hx hp').comp p hi
    have h2 := canonicalTransition_analytic hu (hv p) hp (hs p).1
    apply (hmul.contDiffAt.comp_contMDiffAt (h1.prodMk_space h2)).congr_of_eventuallyEq
    filter_upwards [hn] with q hq
    exact coefficient_of_frame_map hz ha (hv p) hu (((hs p).2.2.2.1 q).mp hq.1) hq.2.2
      hq.1 hq.2.1 _ ((L q).symm_apply_eq.mpr (hL p q hq.1).symm)

end Adapted

variable [IsManifold I(n) ω X] [IsManifold I(m) ω Y]

/-- The canonical line of any nonempty submersion fiber is holomorphically
isomorphic to the ambient canonical line restricted to the fiber.
The two coefficient conditions test the maps in all pairs of frames. -/
theorem fiber_adjunction_of_mem_range (hf : ContMDiff I(n) I(m) ω f)
    (hs : ∀ x, Surjective (mfderiv I(n) I(m) f x)) (hy : y ∈ range f) :
    ∃ c : ChartedSpace V(n - m) Fib(f,y), letI := c
      IsManifold I(n - m) ω Fib(f,y) ∧ ContMDiff I(n - m) I(n) ω (Subtype.val : Fib(f,y) → X) ∧
      (∀ p : Fib(f,y), ∃ (P : V(n) ≃L[ℂ] (V(m) × V(n - m))) (a : OpenPartialHomeomorph X V(n)),
        IsFiberSlice f y P a (chartAt V(n - m) p)) ∧
      ∃ L : ∀ p : Fib(f,y), CanonicalLine (n - m) Fib(f,y) p ≃ₗ[ℂ] CanonicalLine n X p.val,
        ∀ z ∈ maximalAtlas I(n) ω X, ∀ u ∈ maximalAtlas I(n - m) ω Fib(f,y),
          ContMDiffOn I(n - m) 𝓘(ℂ, ℂ) ω (fun q : Fib(f,y) ↦ canonicalCoeff z q.val
            (L q (canonicalFrame u q))) (u.source ∩ Subtype.val ⁻¹' z.source) ∧
          ContMDiffOn I(n - m) 𝓘(ℂ, ℂ) ω (fun q : Fib(f,y) ↦ canonicalCoeff u q
            ((L q).symm (canonicalFrame z q.val))) (u.source ∩ Subtype.val ⁻¹' z.source) := by
  obtain ⟨zP,z,v,hv,c,hc⟩ := submersion_fiber_atlas hf hs hy
  obtain ⟨hM,hat,_⟩ := hc
  have ha (p : Fib(f,y)) : v p ∈ maximalAtlas I(n - m) ω Fib(f,y) := by
    rw [← hat p]
    exact chart_mem_maximalAtlas _
  obtain ⟨L,hL⟩ := identify_adapted_frames z v hv ha
  refine ⟨c, hM, fun p ↦ analytic_slice_inclusion (hv p).2 (ha p) p (hv p).1,
    fun p ↦ ⟨zP, z p, by rw [hat p]; exact (hv p).2⟩, L, ?_⟩
  intro a h₁ u h₂
  exact ⟨fun _ h ↦ (adapted_iso_analytic z v hv ha L hL h₁ h₂ h.1 h.2).1.contMDiffWithinAt,
    fun _ h ↦ (adapted_iso_analytic z v hv ha L hL h₁ h₂ h.1 h.2).2.contMDiffWithinAt⟩

/-- The same local construction works without properness or connectedness.
For an empty fiber the charted space and linear isomorphisms are empty families. -/
theorem fiber_adjunction_all (hf : ContMDiff I(n) I(m) ω f)
    (hs : ∀ x, Surjective (mfderiv I(n) I(m) f x)) (y : Y) :
    ∃ c : ChartedSpace V(n - m) Fib(f,y), letI := c
      IsManifold I(n - m) ω Fib(f,y) ∧ ContMDiff I(n - m) I(n) ω (Subtype.val : Fib(f,y) → X) ∧
      (∀ p : Fib(f,y), ∃ (P : V(n) ≃L[ℂ] (V(m) × V(n - m))) (a : OpenPartialHomeomorph X V(n)),
        IsFiberSlice f y P a (chartAt V(n - m) p)) ∧
      ∃ L : ∀ p : Fib(f,y), CanonicalLine (n - m) Fib(f,y) p ≃ₗ[ℂ] CanonicalLine n X p.val,
        ∀ z ∈ maximalAtlas I(n) ω X, ∀ u ∈ maximalAtlas I(n - m) ω Fib(f,y),
          ContMDiffOn I(n - m) 𝓘(ℂ, ℂ) ω (fun q : Fib(f,y) ↦ canonicalCoeff z q.val
            (L q (canonicalFrame u q))) (u.source ∩ Subtype.val ⁻¹' z.source) ∧
          ContMDiffOn I(n - m) 𝓘(ℂ, ℂ) ω (fun q : Fib(f,y) ↦ canonicalCoeff u q
            ((L q).symm (canonicalFrame z q.val))) (u.source ∩ Subtype.val ⁻¹' z.source) := by
  by_cases hy : y ∈ range f
  · exact fiber_adjunction_of_mem_range hf hs hy
  have hx (p : Fib(f,y)) : False := hy ⟨p.val,p.property⟩
  let c : ChartedSpace V(n - m) Fib(f,y) :=
    { atlas := ∅
      chartAt := fun p ↦ (hx p).elim
      mem_chart_source := fun p ↦ (hx p).elim
      chart_mem_atlas := fun p ↦ (hx p).elim }
  have hM : IsManifold I(n - m) ω Fib(f,y) :=
    isManifold_of_contDiffOn _ _ _ fun _ _ he _ ↦ False.elim he
  exact ⟨c,hM,fun p ↦ (hx p).elim,fun p ↦ (hx p).elim,fun p ↦ (hx p).elim,
    fun _ _ _ _ ↦ ⟨fun p _ ↦ (hx p).elim, fun p _ ↦ (hx p).elim⟩⟩

/-- KAWA Lemma 5.6, second assertion. The fiber charts are induced from
the total-space charts. The linear equivalence and its inverse have
holomorphic coefficients in all local coordinate frames. -/
theorem fiber_adjunction (hf : ContMDiff I(n) I(m) ω f)
    (hs : ∀ x, Surjective (mfderiv I(n) I(m) f x))
    (_hp : IsProperMap f) (_hc : ∀ y, IsConnected (f ⁻¹' {y})) (y : Y) :
    ∃ c : ChartedSpace V(n - m) Fib(f,y), letI := c
      IsManifold I(n - m) ω Fib(f,y) ∧ ContMDiff I(n - m) I(n) ω (Subtype.val : Fib(f,y) → X) ∧
      (∀ p : Fib(f,y), ∃ (P : V(n) ≃L[ℂ] (V(m) × V(n - m))) (a : OpenPartialHomeomorph X V(n)),
        IsFiberSlice f y P a (chartAt V(n - m) p)) ∧
      ∃ L : ∀ p : Fib(f,y), CanonicalLine (n - m) Fib(f,y) p ≃ₗ[ℂ] CanonicalLine n X p.val,
        ∀ z ∈ maximalAtlas I(n) ω X, ∀ u ∈ maximalAtlas I(n - m) ω Fib(f,y),
          ContMDiffOn I(n - m) 𝓘(ℂ, ℂ) ω (fun q : Fib(f,y) ↦ canonicalCoeff z q.val
            (L q (canonicalFrame u q))) (u.source ∩ Subtype.val ⁻¹' z.source) ∧
          ContMDiffOn I(n - m) 𝓘(ℂ, ℂ) ω (fun q : Fib(f,y) ↦ canonicalCoeff u q
            ((L q).symm (canonicalFrame z q.val))) (u.source ∩ Subtype.val ⁻¹' z.source) := by
  exact fiber_adjunction_all hf hs y

end KAWA
