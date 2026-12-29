module

public import SectionCollapseFibration
public import SectionBoundedPotential

/-! # Bounded potentials for the pullback classes of KAWA (4.6) -/

public section
noncomputable section
namespace KAWA
open Set Filter Matrix
open scoped ContDiff Manifold Topology ENNReal ComplexOrder
local notation "V(" d ")" => (Fin d → ℂ)
local notation "J(" d ")" => 𝓘(ℂ,V(d))
variable {n m : ℕ} {X Y : Type*}
  [TopologicalSpace X] [ChartedSpace V(n) X] [IsManifold J(n) ω X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [ChartedSpace V(m) Y] [IsManifold J(m) ω Y]
  {b a : ↥(closedForms n X)} {q : ↥(closedForms m Y)}
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable [T2Space Y] [CompactSpace Y]

/-- The smooth approximation property holds for any representative of a
holomorphic pullback of a Kähler class, including over critical fibers. -/
theorem bounded_potential_of_holomorphic_pull (g : C^ω⟮J(n), X; J(m), Y⟯)
    (hb : IsKahler b) (hq : IsKahler q)
    (he : classOf n X a = holomorphicPullClass g (classOf m Y q)) :
    HasBoundedPotential b a := by
  rw [holomorphicPullClass_apply] at he
  apply (hasBoundedPotential_iff hb).mpr
  apply bounded_approx_of_semipositive_rep hb he
  intro e z hz v
  let f := achart V(m) (g (e.val.symm z))
  have hx : g (e.val.symm z) ∈ f.val.source := mem_chart_source _ _
  rw [holomorphicPull_eval g q e f hz hx,map_smul]
  by_cases hv : fderiv ℂ (f.val ∘ g ∘ e.val.symm) z v = 0
  · rw [hv,ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) (by rfl)]
  exact (hq f _ (f.val.map_source hx) _ hv).le

/-- The bound of Conjecture 4.12 holds up to the actual finite maximal
time of every smooth-base collapse satisfying (4.6). -/
theorem fibration_scalar_lower [Nonempty X] (g : C^ω⟮J(n), X; J(m), Y⟯)
    (hd : m < n) (hb : IsKahler b) (hq : IsKahler q) {r : ℝ} (hr : 0 < r)
    (hclass : classOf n X b = r • firstChernClass b hb + holomorphicPullClass g (classOf m Y q)) :
    let T := r / (2 * Real.pi)
    flowTime b = ENNReal.ofReal T ∧ ScalarPotentialLower b hb T := by
  intro T
  obtain ⟨hT,ht,_,he,_,_,_,⟨w,hw⟩,_⟩ := collapse_of_fibration_class g hd hb hq hr hclass
  refine ⟨ht,(scalarPotentialLower_iff_endpoint hb hT (hw.2.1 T hT le_rfl)).mpr ?_⟩
  exact bounded_potential_of_holomorphic_pull g hb hq ((finite_representative_class hb T).trans he)

end KAWA
