module

public import RNull
public import Mathlib.Topology.Perfect
import LeanGeometry.Geometry.Complex.AnalyticOperations

/-!
# No isolated points of the null locus

Collins–Tosatti, *Kähler currents and null loci*, arXiv:1304.5216v5,
Definition 2.1(ii), p. 8, and the observation immediately before
Lemma 3.1 in §3, p. 11. A positive-dimensional regular patch supplies
two points of each irreducible witness. Preconnectedness of the entire
witness then rules out isolated points, including at its singular points.

This concerns the union defined by regular-part integrals. Lemma 3.1
itself concerns the non-Kähler locus and requires a separate argument.
-/

public section
namespace KAWA.CT
open Set Filter
open scoped Manifold ContDiff Topology

variable {m n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
local notation "Q" => (Fin n → ℂ)

/-- One regular patch of positive dimension suffices for every point of
the irreducible analytic subvariety to be an accumulation point. -/
theorem perfect_of_positive_regularPart {V : Set X} (hm : 0 < m)
    (hV : IsIrreducibleAnalyticSubvariety Q V) (hr : (regularPart (n := n) m V).Nonempty) :
    Perfect V := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨x,hx,hx'⟩ := hr
  obtain ⟨P,hP⟩ := mem_iUnion.mp hx'
  obtain ⟨z,hz,_⟩ := (show x ∈ P.g '' P.U by rw [P.image]; exact ⟨hx,hP⟩)
  obtain ⟨w,⟨hw,_⟩,hne⟩ := preperfect_iff_nhds.mp PerfectSpace.univ_preperfect z
    (mem_univ z) P.U (P.open_U.mem_nhds hz)
  have hn : V.Nontrivial :=
    ⟨P.g w,(patch_mem P hw).1.1,P.g z,(patch_mem P hz).1.1,
      fun he ↦ hne ((P.inverse hw).symm.trans ((congrArg P.r he).trans (P.inverse hz)))⟩
  exact ⟨hV.analytic.isClosed,hV.isPreconnected.preperfect_of_nontrivial hn⟩

/-- Every neighborhood of a null point contains a distinct point of the
same irreducible subvariety with vanishing top integral. -/
theorem integralNull_no_isolated {α : ↥(closedForms n X)} {x : X} (hx : x ∈ integralNull α)
    {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ (m : ℕ) (V : Set X), 0 < m ∧ IsIrreducibleAnalyticSubvariety Q V ∧
      (regularPart (n := n) m V).Nonempty ∧ regularIntegral m V α = 0 ∧
      x ∈ V ∧ V ⊆ integralNull α ∧ ∃ y ∈ U ∩ V, y ≠ x := by
  obtain ⟨m,V,hm,hV,hr,hxV,hz⟩ := hx
  exact ⟨m,V,hm,hV,hr,hz,hxV,fun _ hy ↦ ⟨m,V,hm,hV,hr,hy,hz⟩,
    preperfect_iff_nhds.mp (perfect_of_positive_regularPart hm hV hr).acc x hxV U hU⟩

/-- The null locus has no isolated points. This does not assume that the
null locus is closed or that resolutions of the subvarieties are available. -/
theorem integralNull_preperfect (α : ↥(closedForms n X)) : Preperfect (integralNull α) := by
  apply preperfect_iff_nhds.mpr
  intro x hx U hU
  obtain ⟨_,_,_,_,_,_,_,hsub,y,⟨hy,hy'⟩,hne⟩ := integralNull_no_isolated hx hU
  exact ⟨y,⟨hy,hsub hy'⟩,hne⟩

end KAWA.CT
