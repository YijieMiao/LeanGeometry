module

public import LeanWorkspace.KAWA.Irreducible
public import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! # Operations on the analytic subvarieties in KAWA §2.4

Intersecting two zero sets concatenates the equations. To take the union, use all
pairwise products. At points outside a given closed variety the equation 1 = 0 works
on its complement. No global holomorphic extension of any local equation is used.
-/

public section
namespace KAWA
open scoped Manifold ContDiff
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ω X] {V W : Set X}

namespace IsAnalyticSubvariety

theorem isClosed (hV : IsAnalyticSubvariety E V) : IsClosed V := hV.1

theorem isCompact (hV : IsAnalyticSubvariety E V) : IsCompact V := hV.isClosed.isCompact

theorem empty : IsAnalyticSubvariety E (∅ : Set X) :=
  ⟨isClosed_empty, fun x hx ↦ False.elim (notMem_empty x hx)⟩

theorem univ : IsAnalyticSubvariety E (Set.univ : Set X) := by
  refine ⟨isClosed_univ, fun x _ ↦ ⟨Set.univ, isOpen_univ, mem_univ x, 1,
    Nat.one_pos, fun _ _ ↦ 0, fun _ ↦ mdifferentiableOn_const, ?_⟩⟩
  ext
  simp

/-- Local equations can be chosen even at points of the complement. -/
theorem local_equations (hV : IsAnalyticSubvariety E V) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ N : ℕ, 0 < N ∧ ∃ f : Fin N → X → ℂ,
      (∀ i, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (f i) U) ∧
      ∀ y ∈ U, y ∈ V ↔ ∀ i, f i y = 0 := by
  by_cases hx : x ∈ V
  · obtain ⟨U, ho, hxU, n, hn, f, hf, he⟩ := hV.2 x hx
    refine ⟨U, ho, hxU, n, hn, f, hf, fun y hy ↦ ?_⟩
    have h : y ∈ V ∩ U ↔ y ∈ {z ∈ U | ∀ i, f i z = 0} := by rw [he]
    simpa only [mem_inter_iff, mem_ofPred_eq, hy, and_true, true_and] using h
  refine ⟨Vᶜ, hV.isClosed.isOpen_compl, hx, 1, Nat.one_pos, fun _ _ ↦ 1,
    fun _ ↦ mdifferentiableOn_const, fun y hy ↦ ?_⟩
  exact ⟨fun h ↦ False.elim (hy h), fun h ↦ False.elim (one_ne_zero (h 0))⟩

omit [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ, E) ω X] in
/-- Number a finite family of local equations, adjoining one redundant equation.
This also handles a family with no equations, in particular dimension zero. -/
private theorem enumerate {ι : Type*} [Fintype ι] {U : Set X}
    (f : ι → X → ℂ) (hf : ∀ i, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (f i) U)
    (he : ∀ y ∈ U, y ∈ V ↔ ∀ i, f i y = 0) :
    ∃ N : ℕ, 0 < N ∧ ∃ g : Fin N → X → ℂ,
      (∀ i, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (g i) U) ∧
      V ∩ U = {y ∈ U | ∀ i, g i y = 0} := by
  let e := (Fintype.equivFin (Option ι)).symm
  let g : Option ι → X → ℂ := fun i ↦ i.elim (fun _ ↦ 0) f
  refine ⟨Fintype.card (Option ι), Fintype.card_pos, g ∘ e, ?_, ?_⟩
  · intro i
    change MDifferentiableOn _ _ (g (e i)) U
    cases e i with
    | none => exact mdifferentiableOn_const
    | some j => exact hf j
  ext y
  change (y ∈ V ∧ y ∈ U) ↔ y ∈ U ∧ ∀ i, g (e i) y = 0
  rw [and_comm, e.forall_congr_right (q := fun j ↦ g j y = 0)]
  refine and_congr_right fun hy ↦ (he y hy).trans ?_
  constructor
  · rintro h (_ | i)
    · rfl
    · exact h i
  · exact fun h i ↦ h (some i)

/-- A point is cut out by its complex coordinate equations in a chart. -/
theorem singleton (x : X) : IsAnalyticSubvariety E ({x} : Set X) := by
  refine ⟨isClosed_singleton, ?_⟩
  rintro y (rfl : y = x)
  let e := chartAt E y
  let b := Module.finBasis ℂ E
  let l := fun i ↦ (b.coord i).toContinuousLinearMap
  refine ⟨e.source, e.open_source, mem_chart_source E y,
    enumerate (E := E) (fun i z ↦ l i (e z) - l i (e y)) ?_ ?_⟩
  · intro i
    have he : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, E) e e.source :=
      (mdifferentiable_chart (I := 𝓘(ℂ, E)) y).1
    exact ((l i).mdifferentiableOn.comp he (u := Set.univ) (fun _ _ ↦ trivial)).sub
      mdifferentiableOn_const
  · intro z hz
    constructor
    · rintro (rfl : z = y) i
      exact sub_self _
    · intro h
      exact e.injOn hz (mem_chart_source E y) (b.ext_elem (fun i ↦ sub_eq_zero.mp (h i)))

theorem inter (hV : IsAnalyticSubvariety E V) (hW : IsAnalyticSubvariety E W) :
    IsAnalyticSubvariety E (V ∩ W) := by
  refine ⟨hV.isClosed.inter hW.isClosed, fun x _ ↦ ?_⟩
  obtain ⟨U, ho, hx, n, _, f, hf, he⟩ := hV.local_equations x
  obtain ⟨U', ho', hx', m, _, g, hg, he'⟩ := hW.local_equations x
  refine ⟨U ∩ U', ho.inter ho', ⟨hx, hx'⟩, enumerate (E := E) (Sum.elim f g) ?_ ?_⟩
  · rintro (i | j)
    · exact (hf i).mono inter_subset_left
    · exact (hg j).mono inter_subset_right
  · intro y hy
    rw [mem_inter_iff, he y hy.1, he' y hy.2]
    exact ⟨fun h ↦ Sum.rec h.1 h.2, fun h ↦ ⟨fun i ↦ h (.inl i), fun j ↦ h (.inr j)⟩⟩

theorem union (hV : IsAnalyticSubvariety E V) (hW : IsAnalyticSubvariety E W) :
    IsAnalyticSubvariety E (V ∪ W) := by
  refine ⟨hV.isClosed.union hW.isClosed, fun x _ ↦ ?_⟩
  obtain ⟨U, ho, hx, n, _, f, hf, he⟩ := hV.local_equations x
  obtain ⟨U', ho', hx', m, _, g, hg, he'⟩ := hW.local_equations x
  refine ⟨U ∩ U', ho.inter ho', ⟨hx, hx'⟩, enumerate (E := E)
    (fun p : Fin n × Fin m ↦ f p.1 * g p.2) ?_ ?_⟩
  · exact fun p ↦ ((hf p.1).mono inter_subset_left).mul ((hg p.2).mono inter_subset_right)
  · intro y hy
    rw [mem_union, he y hy.1, he' y hy.2]
    constructor
    · rintro (h | h) ⟨i, j⟩
      · exact mul_eq_zero_of_left (h i) _
      · exact mul_eq_zero_of_right _ (h j)
    · intro h
      by_cases hh : ∀ i, f i y = 0
      · exact Or.inl hh
      obtain ⟨i, hi⟩ := not_forall.mp hh
      exact Or.inr (fun j ↦ (mul_eq_zero.mp (h (i, j))).resolve_left hi)

theorem biUnion {ι : Type*} {s : Set ι} (hs : s.Finite) {W : ι → Set X}
    (hW : ∀ i ∈ s, IsAnalyticSubvariety E (W i)) :
    IsAnalyticSubvariety E (⋃ i ∈ s, W i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [biUnion_empty]; exact empty
  | @insert i s _ _ ih =>
    rw [biUnion_insert]
    exact (hW i (mem_insert i s)).union (ih fun j hj ↦ hW j (mem_insert_of_mem _ hj))

theorem biInter {ι : Type*} {s : Set ι} (hs : s.Finite) {W : ι → Set X}
    (hW : ∀ i ∈ s, IsAnalyticSubvariety E (W i)) :
    IsAnalyticSubvariety E (⋂ i ∈ s, W i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [biInter_empty]; exact univ
  | @insert i s _ _ ih =>
    rw [biInter_insert]
    exact (hW i (mem_insert i s)).inter (ih fun j hj ↦ hW j (mem_insert_of_mem _ hj))

theorem iUnion {ι : Type*} [Finite ι] {W : ι → Set X}
    (hW : ∀ i, IsAnalyticSubvariety E (W i)) : IsAnalyticSubvariety E (⋃ i, W i) := by
  rw [← biUnion_univ]
  exact biUnion finite_univ (fun i _ ↦ hW i)

theorem iInter {ι : Type*} [Finite ι] {W : ι → Set X}
    (hW : ∀ i, IsAnalyticSubvariety E (W i)) : IsAnalyticSubvariety E (⋂ i, W i) := by
  rw [← biInter_univ]
  exact biInter finite_univ (fun i _ ↦ hW i)

/-- Every finite set of points is an analytic subvariety, in any complex dimension. -/
theorem of_finite (hV : V.Finite) : IsAnalyticSubvariety E V := by
  induction V, hV using Set.Finite.induction_on with
  | empty => exact empty
  | @insert x s _ _ ih => exact (singleton x).union ih

/-- Restriction to an open set is locally analytic. It is an analytic subvariety
of the ambient manifold if the restricted set is closed there. -/
theorem inter_of_isOpen (hV : IsAnalyticSubvariety E V) {U : Set X} (ho : IsOpen U)
    (hc : IsClosed (V ∩ U)) : IsAnalyticSubvariety E (V ∩ U) := by
  refine ⟨hc, fun x hx ↦ ?_⟩
  obtain ⟨B, hb, hxB, _, _, f, hf, he⟩ := hV.local_equations x
  refine ⟨B ∩ U, hb.inter ho, ⟨hxB, hx.2⟩, enumerate (E := E) f
    (fun i ↦ (hf i).mono inter_subset_left) ?_⟩
  intro y hy
  rw [mem_inter_iff, and_iff_left hy.2, he y hy.1]

end IsAnalyticSubvariety

namespace IsIrreducibleAnalyticSubvariety

theorem analytic (hV : IsIrreducibleAnalyticSubvariety E V) :
    IsAnalyticSubvariety E V := hV.1

/-- Under the literal two-piece definition in the notes, the empty set qualifies. -/
theorem empty : IsIrreducibleAnalyticSubvariety E (∅ : Set X) := by
  refine ⟨.empty, ?_⟩
  rintro ⟨A, B, _, _, ha, _, he⟩
  exact ha (eq_empty_of_subset_empty (he ▸ (subset_union_left : A ⊆ A ∪ B)))

theorem singleton (x : X) : IsIrreducibleAnalyticSubvariety E ({x} : Set X) := by
  refine ⟨.singleton x, ?_⟩
  rintro ⟨A, B, _, _, ha, hb, he⟩
  have hs : A ⊆ {x} ∧ B ⊆ {x} := union_subset_iff.mp he.ge
  have hx : x ∈ A ∪ B := he ▸ mem_singleton x
  exact hx.elim (fun h ↦ ha (hs.1.antisymm (singleton_subset_iff.mpr h)))
    (fun h ↦ hb (hs.2.antisymm (singleton_subset_iff.mpr h)))

/-- The prime property with respect to covers by two analytic subvarieties. -/
theorem subset_union {A B : Set X} (hV : IsIrreducibleAnalyticSubvariety E V)
    (hA : IsAnalyticSubvariety E A) (hB : IsAnalyticSubvariety E B)
    (h : V ⊆ A ∪ B) : V ⊆ A ∨ V ⊆ B := by
  by_contra! hn
  exact hV.2 ⟨V ∩ A, V ∩ B, hV.analytic.inter hA, hV.analytic.inter hB,
    fun e ↦ hn.1 (inter_eq_left.mp e), fun e ↦ hn.2 (inter_eq_left.mp e),
    (inter_eq_self_of_subset_left h).symm.trans (inter_union_distrib_left V A B)⟩

theorem subset_biUnion {ι : Type*} {s : Set ι} (hs : s.Finite) {W : ι → Set X}
    (hW : ∀ i ∈ s, IsAnalyticSubvariety E (W i))
    (hV : IsIrreducibleAnalyticSubvariety E V) (hne : V.Nonempty)
    (h : V ⊆ ⋃ i ∈ s, W i) : ∃ i ∈ s, V ⊆ W i := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    rw [biUnion_empty] at h
    exact False.elim (hne.ne_empty (eq_empty_of_subset_empty h))
  | @insert i s _ hs ih =>
    rw [biUnion_insert] at h
    have h' : ∀ j ∈ s, IsAnalyticSubvariety E (W j) :=
      fun j hj ↦ hW j (mem_insert_of_mem _ hj)
    rcases hV.subset_union (hW i (mem_insert i s)) (.biUnion hs h') h with hi | ht
    · exact ⟨i, mem_insert _ _, hi⟩
    obtain ⟨j, hj, hv⟩ := ih h' ht
    exact ⟨j, mem_insert_of_mem _ hj, hv⟩

/-- The underlying analytic set is preconnected. This concerns the whole set,
not the stronger statement in §2.4 about its regular locus. -/
theorem isPreconnected (hV : IsIrreducibleAnalyticSubvariety E V) : IsPreconnected V := by
  intro U W hu hw hcover hU hW
  by_contra hd
  have h1 : V ∩ U = V ∩ Wᶜ := by
    ext x
    exact ⟨fun h ↦ ⟨h.1, fun hw' ↦ hd ⟨x, h.1, h.2, hw'⟩⟩,
      fun h ↦ ⟨h.1, (hcover h.1).resolve_right h.2⟩⟩
  have h2 : V ∩ W = V ∩ Uᶜ := by
    ext x
    exact ⟨fun h ↦ ⟨h.1, fun hu' ↦ hd ⟨x, h.1, hu', h.2⟩⟩,
      fun h ↦ ⟨h.1, (hcover h.1).resolve_left h.2⟩⟩
  have ha := hV.analytic.inter_of_isOpen hu (h1.symm ▸ hV.analytic.isClosed.inter hw.isClosed_compl)
  have hb := hV.analytic.inter_of_isOpen hw (h2.symm ▸ hV.analytic.isClosed.inter hu.isClosed_compl)
  have h : V ⊆ V ∩ U ∪ V ∩ W := by
    rw [← inter_union_distrib_left, inter_eq_self_of_subset_left hcover]
  rcases hV.subset_union ha hb h with h | h
  · obtain ⟨x, hx, hxW⟩ := hW
    exact hd ⟨x, hx, (h hx).2, hxW⟩
  · obtain ⟨x, hx, hxU⟩ := hU
    exact hd ⟨x, hx, hxU, (h hx).2⟩

end IsIrreducibleAnalyticSubvariety
end KAWA
