module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Order.Disjointed
import Mathlib.Data.Fintype.EquivFin

/-!
# A measurable partition subordinate to chart sources

Pull a finite chart cover back along a map continuous on the prescribed
Borel piece. Intersecting the preimages with this piece before removing
overlaps avoids any measurability assumption outside it.
-/

public section
noncomputable section
namespace KAWA.CT
open Set MeasureTheory

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]
  [CompactSpace Y]
local notation "E" => EuclideanSpace ℂ (Fin m)
local notation "V" => (Fin m → ℂ)
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- A finite Borel partition of the domain on which each piece maps into
one preferred chart source. Empty pieces are allowed. -/
theorem chart_partition {s : Set E} (hs : @MeasurableSet E (borel E) s)
    {l : E → Y} (hl : ContinuousOn l s) :
    ∃ (k : ℕ) (a : Fin k → Y) (S : Fin k → Set E),
      (∀ i, @MeasurableSet E (borel E) (S i)) ∧ Pairwise (Function.onFun Disjoint S) ∧
      (⋃ i, S i) = s ∧ ∀ i, MapsTo l (S i) (chartAt V (a i)).source := by
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover (fun y : Y ↦ (chartAt V y).source)
    (fun y ↦ (chartAt V y).open_source)
    (fun y _ ↦ mem_iUnion.mpr ⟨y, mem_chart_source V y⟩)
  let e := (Fintype.equivFin ↥J).symm
  let a := fun i ↦ (e i).val
  let T := fun i ↦ l ⁻¹' (chartAt V (a i)).source ∩ s
  have hT (i) : MeasurableSet (T i) := by
    obtain ⟨U, hU, he⟩ := continuousOn_iff'.mp hl _ (chartAt V (a i)).open_source
    rw [show T i = U ∩ s from he]
    exact hU.measurableSet.inter hs
  refine ⟨_, a, disjointed T, ?_, disjoint_disjointed T, ?_, ?_⟩
  · intro i
    rw [disjointed_eq_inter_compl]
    exact (hT i).inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hT j).compl)
  · rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_right) fun z hz ↦ ?_
    obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.mp (hJ (mem_univ (l z)))
    refine mem_iUnion.mpr ⟨e.symm ⟨y, hy⟩, ?_, hz⟩
    change l z ∈ (chartAt V (e (e.symm ⟨y, hy⟩)).val).source
    rw [e.apply_symm_apply]
    exact hy'
  · exact fun i _ hz ↦ (disjointed_subset T i hz).1

end KAWA.CT
