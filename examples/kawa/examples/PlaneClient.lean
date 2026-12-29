module

import PlaneLine
import SphereFlow
import Mathlib.Util.AssertNoSorry

/-! # Client of the three affine charts, Fubini–Study form and both pullbacks -/

noncomputable section
namespace KAWA.Plane
open Set Projectivization Filter
open scoped LinearAlgebra.Projectivization Topology Manifold ContDiff
local notation "V" => (Fin 2 → ℂ)
local notation "W" => (Fin 3 → ℂ)
local notation "Q" => ℙ ℂ (Fin 2 → ℂ)
local notation "R" => ℙ ℂ (Fin 3 → ℂ)
local notation "P" => OnePoint ℂ
local notation "U" => (Fin 1 → ℂ)
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example : CompactSpace (ℙ ℂ (Fin 3 → ℂ)) := inferInstance
example : T2Space (ℙ ℂ (Fin 3 → ℂ)) := inferInstance
example : ConnectedSpace (ℙ ℂ (Fin 3 → ℂ)) := inferInstance
example : SecondCountableTopology (ℙ ℂ (Fin 3 → ℂ)) := inferInstance
example : IsManifold 𝓘(ℂ,V) ω (ℙ ℂ (Fin 3 → ℂ)) := inferInstance

example (i : Fin 3) : achart V ((chart i).val.symm 0) = chart i ∧
    (chart i).val.source = {p : Space | p.rep i ≠ 0} ∧
    (chart i).val.target = univ :=
  ⟨achart_zero i,Set.ext (source_iff i),target_eq _⟩

example (e : Chart 2 Space) (z : V) : IsKahler fubiniStudy ∧
    fubiniStudy.val e z = localDDC (fun y : V ↦ Real.log (1 + ‖y 0‖^2 + ‖y 1‖^2)) z ∧
    metricMatrix fubiniStudy e z = Ruled.ambientM true z :=
  ⟨fubiniStudy_kahler,rfl,fubiniStudy_matrix e z⟩

example (e : Chart 2 Ruled.Surface) (f : Chart 2 Space) (z : V)
    (h : Ruled.blowdown (e.val.symm z) ∈ f.val.source) (u v : V) :
    ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ω Ruled.blowdown ∧
    Ruled.ambientForm.val e z ![u,v] =
      fubiniStudy.val f (f.val (Ruled.blowdown (e.val.symm z)))
        ![fderiv ℂ (f.val ∘ Ruled.blowdown ∘ e.val.symm) z u,
          fderiv ℂ (f.val ∘ Ruled.blowdown ∘ e.val.symm) z v] :=
  ⟨blowdown_contMDiff,blowdown_pullback e f z h u v⟩

example : Topology.IsClosedEmbedding line ∧ ContMDiff 𝓘(ℂ,U) 𝓘(ℂ,V) ω line ∧
    range line = {p : Space | p.rep 2 = 0} :=
  ⟨line_embedding,line_contMDiff,range_line⟩

/-- Simultaneous verification of the pullback law and the 2π normalization. -/
example : ∃ w : ↥(closedForms 1 P), (∀ (e : Chart 1 P) (f : Chart 2 Space) z,
    line (e.val.symm z) ∈ f.val.source → ∀ u v : U,
    w.val e z ![u,v] = fubiniStudy.val f (f.val (line (e.val.symm z)))
      ![fderiv ℂ (f.val ∘ line ∘ e.val.symm) z u,
        fderiv ℂ (f.val ∘ line ∘ e.val.symm) z v]) ∧
    topPowerIntegral Sphere.fubiniStudy_kahler w = 2 * Real.pi :=
  ⟨Sphere.fubiniStudy,line_pullback,Sphere.fubiniStudy_top_integral⟩

assert_no_sorry KAWA.Plane.Space
assert_no_sorry KAWA.Plane.instT2
assert_no_sorry KAWA.Plane.instCompact
assert_no_sorry KAWA.Plane.entry
assert_no_sorry KAWA.Plane.lift
assert_no_sorry KAWA.Plane.lift_pivot
assert_no_sorry KAWA.Plane.lift_ne
assert_no_sorry KAWA.Plane.lift_entry
assert_no_sorry KAWA.Plane.coords
assert_no_sorry KAWA.Plane.lift_coords
assert_no_sorry KAWA.Plane.coords_mk
assert_no_sorry KAWA.Plane.lift_smooth
assert_no_sorry KAWA.Plane.affine
assert_no_sorry KAWA.Plane.cover
assert_no_sorry KAWA.Plane.instCharted
assert_no_sorry KAWA.Plane.chart
assert_no_sorry KAWA.Plane.chart_cases
assert_no_sorry KAWA.Plane.target_eq
assert_no_sorry KAWA.Plane.source_iff
assert_no_sorry KAWA.Plane.chart_symm
assert_no_sorry KAWA.Plane.overlap
assert_no_sorry KAWA.Plane.transition
assert_no_sorry KAWA.Plane.achart_zero
assert_no_sorry KAWA.Plane.transition_smooth
assert_no_sorry KAWA.Plane.instManifold
assert_no_sorry KAWA.Plane.instPathConnected
assert_no_sorry KAWA.Plane.instSecondCountable
assert_no_sorry KAWA.Plane.weight
assert_no_sorry KAWA.Plane.fubiniStudy
assert_no_sorry KAWA.Plane.fubiniStudy_local
assert_no_sorry KAWA.Plane.fubiniStudy_matrix
assert_no_sorry KAWA.Plane.fubiniStudy_kahler
assert_no_sorry KAWA.Plane.project
assert_no_sorry KAWA.Plane.project_smooth
assert_no_sorry KAWA.Plane.project_lift
assert_no_sorry KAWA.Plane.project_symm
assert_no_sorry KAWA.Plane.blowdown_contMDiff
assert_no_sorry KAWA.Plane.project_weight
assert_no_sorry KAWA.Plane.project_pullback
assert_no_sorry KAWA.Plane.blowdown_pullback
assert_no_sorry KAWA.Plane.line
assert_no_sorry KAWA.Plane.line_projective
assert_no_sorry KAWA.Plane.line_contMDiff
assert_no_sorry KAWA.Plane.line_embedding
assert_no_sorry KAWA.Plane.range_line
assert_no_sorry KAWA.Plane.line_symm
assert_no_sorry KAWA.Plane.line_pullback

#print axioms KAWA.Plane.Space
#print axioms KAWA.Plane.instT2
#print axioms KAWA.Plane.instCompact
#print axioms KAWA.Plane.entry
#print axioms KAWA.Plane.lift
#print axioms KAWA.Plane.lift_pivot
#print axioms KAWA.Plane.lift_ne
#print axioms KAWA.Plane.lift_entry
#print axioms KAWA.Plane.coords
#print axioms KAWA.Plane.lift_coords
#print axioms KAWA.Plane.coords_mk
#print axioms KAWA.Plane.lift_smooth
#print axioms KAWA.Plane.affine
#print axioms KAWA.Plane.cover
#print axioms KAWA.Plane.instCharted
#print axioms KAWA.Plane.chart
#print axioms KAWA.Plane.chart_cases
#print axioms KAWA.Plane.target_eq
#print axioms KAWA.Plane.source_iff
#print axioms KAWA.Plane.chart_symm
#print axioms KAWA.Plane.overlap
#print axioms KAWA.Plane.transition
#print axioms KAWA.Plane.achart_zero
#print axioms KAWA.Plane.transition_smooth
#print axioms KAWA.Plane.instManifold
#print axioms KAWA.Plane.instPathConnected
#print axioms KAWA.Plane.instSecondCountable
#print axioms KAWA.Plane.weight
#print axioms KAWA.Plane.fubiniStudy
#print axioms KAWA.Plane.fubiniStudy_local
#print axioms KAWA.Plane.fubiniStudy_matrix
#print axioms KAWA.Plane.fubiniStudy_kahler
#print axioms KAWA.Plane.project
#print axioms KAWA.Plane.project_smooth
#print axioms KAWA.Plane.project_lift
#print axioms KAWA.Plane.project_symm
#print axioms KAWA.Plane.blowdown_contMDiff
#print axioms KAWA.Plane.project_weight
#print axioms KAWA.Plane.project_pullback
#print axioms KAWA.Plane.blowdown_pullback
#print axioms KAWA.Plane.line
#print axioms KAWA.Plane.line_projective
#print axioms KAWA.Plane.line_contMDiff
#print axioms KAWA.Plane.line_embedding
#print axioms KAWA.Plane.range_line
#print axioms KAWA.Plane.line_symm
#print axioms KAWA.Plane.line_pullback

end KAWA.Plane
