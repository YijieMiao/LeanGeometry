module

public import CTGerms

/-! # Local finiteness of the active branches of a Richberg envelope -/

public section
noncomputable section
namespace KAWA.CT
open Set Filter
open scoped Topology
variable {X : Type*} [TopologicalSpace X] {x : X} {u v w : X → WithBot ℝ}
set_option maxHeartbeats 850000

variable {ι : Type*} [Fintype ι]
open scoped Classical

/-- A maximum over precisely those patches that contain the argument. -/
@[expose] def patchMax (U : ι → Set X) (f : ι → X → WithBot ℝ) (y : X) : WithBot ℝ :=
  (Finset.univ.filter fun i ↦ y ∈ U i).sup fun i ↦ f i y

variable {U : ι → Set X} {f : ι → X → WithBot ℝ}

omit [TopologicalSpace X] in
theorem le_patchMax {i : ι} (hi : x ∈ U i) : f i x ≤ patchMax U f x :=
  Finset.le_sup (f := fun j ↦ f j x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)

/-- Boundary branches are discarded only after a neighbourhood comparison.
The surviving index set is constant on a neighbourhood of x. -/
theorem patchMax_local (ho : ∀ i, IsOpen (U i)) {j : ι} (hj : x ∈ U j)
    (hd : ∀ i, x ∈ closure (U i) → x ∉ U i → ∀ᶠ y in 𝓝 x, f i y ≤ f j y) :
    ∃ s : Finset ι, j ∈ s ∧ ∀ᶠ y in 𝓝 x,
      (∀ i ∈ s, y ∈ U i) ∧ patchMax U f y = s.sup (fun i ↦ f i y) := by
  let s := Finset.univ.filter fun i ↦ x ∈ U i
  have hm (i : ι) : i ∈ s ↔ x ∈ U i := by simp [s]
  have hjs := (hm j).mpr hj
  refine ⟨s,hjs,?_⟩
  have h1 : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, y ∈ U i :=
    (eventually_all_finite s.finite_toSet).mpr fun i hi ↦
      (ho i).eventually_mem ((hm i).mp hi)
  have h2 : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ U i → i ∉ s → f i y ≤ f j y := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i ∈ s
    · exact .of_forall fun _ _ h ↦ False.elim (h hi)
    by_cases hc : x ∈ closure (U i)
    · filter_upwards [hd i hc (mt (hm i).mpr hi)] with y hy _ _ using hy
    filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hc] with y hy h
    exact False.elim (hy (subset_closure h))
  filter_upwards [h1,h2] with y hy hy'
  refine ⟨hy,le_antisymm (Finset.sup_le_iff.mpr ?_) (Finset.sup_le_iff.mpr ?_)⟩
  · intro i hi
    by_cases h : i ∈ s
    · exact Finset.le_sup (f := fun k ↦ f k y) h
    exact (hy' i (Finset.mem_filter.mp hi).2 h).trans
      (Finset.le_sup (f := fun k ↦ f k y) hjs)
  · exact fun i hi ↦ le_patchMax (hy i hi)

/-- Local equality with a finite maximum transfers both the continuous
difference and the common pole set, without subtracting two infinities. -/
theorem diffAt_patchMax {s : Finset ι} (hs : s.Nonempty)
    (he : ∀ᶠ y in 𝓝 x, patchMax U f y = s.sup (fun i ↦ f i y))
    (h : ∀ i ∈ s, DiffAt (f i) v x) : DiffAt (patchMax U f) v x := by
  obtain ⟨d,hd,hh⟩ := diffAt_sup hs h
  refine ⟨d,hd,?_⟩
  filter_upwards [he,hh] with y hy hhy using hy.trans hhy

/-- Find a branch that touches the envelope from below. -/
theorem patchMax_active (ho : ∀ i, IsOpen (U i)) {j : ι} (hj : x ∈ U j) :
    ∃ i, x ∈ U i ∧ f i x = patchMax U f x ∧ ∀ᶠ y in 𝓝 x, f i y ≤ patchMax U f y := by
  let s := Finset.univ.filter fun i ↦ x ∈ U i
  have hs : s.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup s hs (fun i ↦ f i x)
  have hx : x ∈ U i := (Finset.mem_filter.mp hi).2
  exact ⟨i,hx,he.symm,((ho i).eventually_mem hx).mono fun _ h ↦ le_patchMax h⟩

end KAWA.CT
