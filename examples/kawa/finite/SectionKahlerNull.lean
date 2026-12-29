module

public import SectionSurfaceNull
import all SectionPositiveMass
import Mathlib.Tactic.FinCases

/-! # An interior class represented by a Kähler metric has empty null locus -/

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

private theorem kahler_interior_mass {q : ↥(closedForms 2 Surface)} (hq : IsKahler q) {A : Set Surface} {x : Surface}
    (hx : x ∈ interior A) : regularMass q A ≠ 0 := by
  let f := achart V x
  let z := f.val x
  have hs : x ∈ f.val.source := mem_chart_source _ _
  have hz : z ∈ f.val.target := f.val.map_source hs
  have he : f.val.symm z = x := f.val.left_inv hs
  have hp := metricMatrix_posDef hq f hz
  have hd : 0 < surfaceDensity q f z :=
    mul_pos (by norm_num) (Complex.pos_iff.mp hp.det_pos).1
  have h : ∀ᶠ y in 𝓝 z, y ∈ f.val.target ∧ f.val.symm y ∈ interior A :=
    (f.val.open_target.eventually_mem hz).and ((f.val.symm.continuousAt hz).eventually
      (isOpen_interior.eventually_mem (by rw [he]; exact hx)))
  obtain ⟨D,hD,ha,hi⟩ := positive_patch (surfaceDensity_continuous q f hz) hd h
  intro hn
  exact hi.ne' ((regularMass_zero_iff q).mp hn (.surface f D hD ha))

private theorem kahler_curve_mass {q : ↥(closedForms 2 Surface)} (hq : IsKahler q) {A : Set Surface} {x : Surface}
    {e : OpenPartialHomeomorph Surface V} (he : e ∈ maximalAtlas J ω Surface)
    (hx : x ∈ e.source) (ha : x ∈ A)
    (hA : ∀ y ∈ e.source, y ∈ A ↔ e y 1 = 0) : regularMass q A ≠ 0 := by
  let f := achart V x
  let ζ := e x 0
  have ha' : curveAxis ζ = e x := by
    funext i
    fin_cases i
    · rfl
    · exact ((hA x hx).mp ha).symm
  have hz : curveAxis ζ ∈ e.target := ha'.symm ▸ e.map_source hx
  have hi : e.symm (curveAxis ζ) = x := by rw [ha',e.left_inv hx]
  have hs : e.symm (curveAxis ζ) ∈ f.val.source := by rw [hi]; exact mem_chart_source _ _
  have ht := f.val.map_source hs
  have hp := metricMatrix_posDef hq f ht
  obtain ⟨hc,hn⟩ := curveDensity_regular q he f hz hs
  have hd : 0 < curveDensity q e f ζ :=
    (positive_iff_posDef hp.isHermitian (metricMatrix_eval q f ht)).mpr hp _ hn
  have h : ∀ᶠ y in 𝓝 ζ, curveAxis y ∈ e.target ∧ e.symm (curveAxis y) ∈ f.val.source :=
    axis_continuous.continuousAt.eventually ((e.open_target.eventually_mem hz).and
      ((e.symm.continuousAt hz).eventually (f.val.open_source.eventually_mem hs)))
  obtain ⟨D,hD,haD,hpos⟩ := positive_patch hc hd h
  intro h0
  exact hpos.ne' ((regularMass_zero_iff q).mp h0 (.curve e he hA f D hD haD))


theorem kahler_null_empty {q : ↥(closedForms 2 Surface)} (hq : IsKahler q) :
    surfaceNullLocus q = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨A,hA,hn,h0,hx⟩
  obtain ⟨e,y,he,hy,hA',_,h⟩ := analytic_surface_patch hA hn isOpen_univ
    ⟨x,hx,mem_univ _⟩
  rcases h with h | h
  · exact kahler_interior_mass hq (mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (e.open_source.mem_nhds hy) h)) h0
  · exact kahler_curve_mass hq he hy hA' h h0

end KAWA.Ruled
