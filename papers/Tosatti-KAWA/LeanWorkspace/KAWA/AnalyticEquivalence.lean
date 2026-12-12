module

public import LeanWorkspace.KAWA.AnalyticSet

/-! # Local equations and the empty analytic subvariety in KAWA §2.4

We compare two conventions for the number of local equations and two
ways of expressing their domains. The last statements record the scope
of the proper-subset assertion about the singular locus on p. 8.
-/

public section

namespace KAWA

open Set TopologicalSpace
open scoped Manifold ContDiff

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ω X]

/-- Allowing the empty system of local equations gives exactly the same
analytic subvarieties as requiring a positive number of equations. -/
theorem isAnalyticSubvariety_iff_allow_zero (V : Set X) :
    IsAnalyticSubvariety E V ↔
    IsClosed V ∧ ∀ x ∈ V, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ (N : ℕ) (f : Fin N → X → ℂ),
        (∀ i, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (f i) U) ∧
        V ∩ U = {y ∈ U | ∀ i, f i y = 0} := by
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun x hx ↦ ?_⟩
    obtain ⟨U, ho, hu, n, _, f, hf, he⟩ := h x hx
    exact ⟨U, ho, hu, n, f, hf, he⟩
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun x hx ↦ ?_⟩
    obtain ⟨U, ho, hu, n, f, hf, he⟩ := h x hx
    cases n with
    | zero =>
      refine ⟨U, ho, hu, 1, Nat.one_pos, fun _ _ ↦ 0, fun _ ↦ mdifferentiableOn_const, ?_⟩
      rw [he]
      ext
      simp
    | succ n => exact ⟨U, ho, hu, n + 1, Nat.succ_pos n, f, hf, he⟩

omit [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ, E) ω X] in
private theorem holomorphic_restriction_iff (U : Opens X) (f : X → ℂ) :
    MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f (U : Set X) ↔
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (f ∘ (Subtype.val : U → X)) := by
  have h (x : U) : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f x.val ↔
      MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (f ∘ (Subtype.val : U → X)) x :=
    differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtype_val f x
  exact ⟨fun hf x ↦ (h x).mp (hf.mdifferentiableAt (U.isOpen.mem_nhds x.property)),
    fun hg x hx ↦ ((h ⟨x, hx⟩).mpr (hg ⟨x, hx⟩)).mdifferentiableWithinAt⟩

/-- Local holomorphic functions may be given on the open manifold itself.
In particular one need not find global holomorphic extensions. -/
theorem isAnalyticSubvariety_iff_open_domain (V : Set X) :
    IsAnalyticSubvariety E V ↔
    IsClosed V ∧ ∀ x ∈ V, ∃ U : Opens X, x ∈ U ∧
      ∃ (N : ℕ) (f : Fin N → U → ℂ),
        (∀ i, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (f i)) ∧
        ∀ y : U, y.val ∈ V ↔ ∀ i, f i y = 0 := by
  rw [isAnalyticSubvariety_iff_allow_zero]
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun x hx ↦ ?_⟩
    obtain ⟨U, ho, hu, n, f, hf, he⟩ := h x hx
    let O : Opens X := ⟨U, ho⟩
    refine ⟨O, hu, n, fun i ↦ f i ∘ Subtype.val,
      fun i ↦ (holomorphic_restriction_iff E O (f i)).mp (hf i), fun y ↦ ?_⟩
    have hy : y.val ∈ U := y.property
    have he' : y.val ∈ V ∩ U ↔ y.val ∈ {z ∈ U | ∀ i, f i z = 0} := by rw [he]
    simpa only [mem_inter_iff, mem_ofPred_eq, hy, and_true, true_and, Function.comp_apply] using he'
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun x hx ↦ ?_⟩
    obtain ⟨U, hu, n, f, hf, he⟩ := h x hx
    let g := fun i ↦ Function.extend (Subtype.val : U → X) (f i) 0
    have hg (i) : g i ∘ (Subtype.val : U → X) = f i :=
      Function.extend_comp Subtype.val_injective _ _
    refine ⟨U, U.isOpen, hu, n, g, fun i ↦ (holomorphic_restriction_iff E U (g i)).mpr ?_, ?_⟩
    · rw [hg]
      exact hf i
    ext y
    rw [mem_inter_iff, and_comm, mem_ofPred_eq]
    refine and_congr_right fun hy ↦ (he ⟨y, hy⟩).trans ?_
    exact forall_congr' fun i ↦ by rw [← hg i]; rfl

/-- The literal definition includes the empty analytic set. It cannot
contain any proper subset, regardless of the definition of regularity. -/
theorem empty_analytic_no_proper_subset (X : Type*) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] :
    IsAnalyticSubvariety E (∅ : Set X) ∧ ¬ ∃ S : Set X, S ⊂ (∅ : Set X) := by
  refine ⟨⟨isClosed_empty, fun x hx ↦ (notMem_empty x hx).elim⟩, ?_⟩
  rintro ⟨S, hS⟩
  exact hS.2 (empty_subset S)

/-- No assignment of a subset to each analytic variety can always give a
proper subset. Apply this to the putative singular-locus assignment. -/
theorem not_every_analytic_has_proper_locus (locus : Set X → Set X) :
    ¬ ∀ V : Set X, IsAnalyticSubvariety E V → locus V ⊂ V := by
  obtain ⟨ha, hn⟩ := empty_analytic_no_proper_subset E X
  exact fun h ↦ hn ⟨_, h ∅ ha⟩

/-- The set-theoretic condition on the regular locus that is equivalent
to strict containment of its complement. -/
theorem complement_ssubset_iff_nonempty {Y : Type*} {V R : Set Y} (hR : R ⊆ V) :
    V \ R ⊂ V ↔ R.Nonempty := by
  rw [ssubset_iff_of_subset sdiff_subset]
  constructor
  · rintro ⟨x, hx, hx'⟩
    exact ⟨x, by_contra fun h ↦ hx' ⟨hx, h⟩⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, hR hx, fun h ↦ h.2 hx⟩

end KAWA
