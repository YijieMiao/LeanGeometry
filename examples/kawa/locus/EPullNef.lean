module

public import SectionCollapsePullback
public import LeanGeometry.Geometry.Kahler.Nef

/-! # Holomorphic pullback of nef classes

The pullback of a Kähler form is semipositive, including on the kernel
of the complex differential. A positive perturbation by a Kähler form
on the source gives a Kähler class. Continuity of the cohomology map
then gives the conclusion on the closure of the Kähler cone. -/

public section
noncomputable section
namespace KAWA.CT
open Set IsManifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1400000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {m n : ℕ} {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) Y] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  [T2Space Y] [CompactSpace Y] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms m Y)} {α : ↥(closedForms n X)}
local notation "P" => (Fin m → ℂ)
local notation "Q" => (Fin n → ℂ)
local notation "F" => C^ω⟮𝓘(ℂ,P), Y; 𝓘(ℂ,Q), X⟯

private theorem pull_of_kahler (hb : IsKahler b) (f : F) (hα : IsKahler α) :
    IsNef m Y (classOf m Y (holomorphicPull f α)) := by
  apply (nef_iff m Y _ _ hb).mpr
  intro δ hδ
  refine ⟨0, ?_⟩
  rw [map_zero, add_zero]
  intro e z hz v hv
  refine add_pos_of_nonneg_of_pos ?_ (mul_pos hδ (hb e z hz v hv))
  let j := achart Q (f (e.val.symm z))
  have hj : f (e.val.symm z) ∈ j.val.source := mem_chart_source _ _
  change 0 ≤ (holomorphicPull f α).val e z ![v,Complex.I • v]
  rw [holomorphicPull_eval f α e j hz hj, map_smul]
  by_cases h : fderiv ℂ (j.val ∘ f ∘ e.val.symm) z v = 0
  · rw [ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) h]
  · exact (hα j _ (j.val.map_source hj) _ h).le

/-- An arbitrary holomorphic map from a compact Kähler manifold pulls
nef classes back to nef classes with no rank or dimension restriction. -/
theorem holomorphicPullClass_nef (hb : IsKahler b) (f : F)
    {a : H11 n X} (ha : IsNef n X a) :
    IsNef m Y (holomorphicPullClass f a) := by
  let := moduleTopology ℝ (H11 n X)
  let := moduleTopology ℝ (H11 m Y)
  let := ModuleTopology.continuousAdd ℝ (H11 m Y)
  let := ModuleTopology.continuousSMul ℝ (H11 m Y)
  have hf : Continuous (holomorphicPullClass f) :=
    IsModuleTopology.continuous_of_linearMap _
  have hs : (kahlerCone n X : Set (H11 n X)) ⊆
      holomorphicPullClass f ⁻¹' closure (kahlerCone m Y : Set (H11 m Y)) := by
    rintro _ ⟨q,hq,rfl⟩
    rw [mem_preimage,holomorphicPullClass_apply]
    exact pull_of_kahler hb f hq
  exact closure_minimal hs (isClosed_closure.preimage hf) ha

/-- The representative version is suited to integration on a resolution. -/
theorem holomorphicPull_nef (hb : IsKahler b) (f : F)
    (ha : IsNef n X (classOf n X α)) :
    IsNef m Y (classOf m Y (holomorphicPull f α)) := by
  rw [← holomorphicPullClass_apply]
  exact holomorphicPullClass_nef hb f ha

end KAWA.CT
