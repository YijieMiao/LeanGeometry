module

public import SectionAmbientClass
public import SectionPositiveMass
public import SectionLocalAnalytic
public import SectionLocalEquation

/-!
# Example 4.2. The null locus of the normalized pullback of a line

Every irreducible positive-dimensional subvariety meeting the complement
of E has a regular patch there, even if the given point is singular.
The two possible patch dimensions are treated separately. Vanishing
on E holds for every smooth semipositive representative of a.
-/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter MeasureTheory IsManifold
open scoped ContDiff Manifold Topology ENNReal ComplexOrder
local notation "V" => (Fin 2 → ℂ)
local notation "J" => 𝓘(ℂ,V)
set_option maxHeartbeats 1800000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
local notation "L" => ((2 * Real.pi)⁻¹ • ambientForm)


theorem exceptional_nontrivial : (range exceptional).Nontrivial := by
  obtain ⟨x,y,h⟩ := exists_pair_ne (OnePoint ℂ)
  exact ⟨exceptional x,mem_range_self x,exceptional y,mem_range_self y,
    embedding_exceptional.injective.ne h⟩

theorem regularMass_ne_zero_of_meets_complement {A : Set Surface}
    (ha : IsIrreducibleAnalyticSubvariety V A) (hn : A.Nontrivial)
    (hm : (A ∩ (range exceptional)ᶜ).Nonempty) : regularMass L A ≠ 0 := by
  obtain ⟨e,x,he,hx,hA,hE,hh⟩ := analytic_surface_patch ha hn
    embedding_exceptional.isClosed_range.isOpen_compl hm
  rcases hh with h | h
  · exact positive_interior_mass (mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (e.open_source.mem_nhds hx) h)) (hE hx)
  · exact positive_curve_mass he hx hA (hE hx) h

/-- Compute (2.4) with the smooth form in the displayed formula of Example
4.2. The same points are detected by requiring a common subvariety of zero
mass for all smooth semipositive representatives in the class. -/
theorem null_a :
    classOf 2 Surface ((2 * Real.pi)⁻¹ • ambientForm) = a ∧
    surfaceNullLocus ((2 * Real.pi)⁻¹ • ambientForm) = range exceptional ∧
    ∀ x : Surface, x ∈ range exceptional ↔
      ∃ A : Set Surface, IsIrreducibleAnalyticSubvariety (Fin 2 → ℂ) A ∧ A.Nontrivial ∧ x ∈ A ∧
        ∀ q : ↥(closedForms 2 Surface), classOf 2 Surface q = a →
          (∀ (f : Chart 2 Surface) z, z ∈ f.val.target → (metricMatrix q f z).PosSemidef) →
          regularMass q A = 0 := by
  have hc : classOf 2 Surface L = a := map_smul _ _ _
  have hs : surfaceNullLocus L ⊆ range exceptional := by
    rintro x ⟨A,ha,hn,h0,hx⟩
    by_contra h
    exact regularMass_ne_zero_of_meets_complement ha hn ⟨x,hx,h⟩ h0
  refine ⟨hc,Subset.antisymm hs ?_,?_⟩
  · intro x hx
    exact ⟨range exceptional,exceptional_irreducible,exceptional_nontrivial,exceptional_zero_mass,hx⟩
  · intro x
    constructor
    · intro h
      exact ⟨range exceptional,exceptional_irreducible,exceptional_nontrivial,h,
        fun _ he hq ↦ exceptional_zero_mass_of_class hq he⟩
    · rintro ⟨A,ha,hn,hx,h⟩
      exact hs ⟨A,ha,hn,h L hc (fun f _ hz ↦ normalized_ambient_semipositive f hz),hx⟩

end KAWA.Ruled
