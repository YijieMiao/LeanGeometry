module

public import SectionSurfaceDensity
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Positive regular-part mass from one chart meeting the complement of E -/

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


private theorem positive_patch {Y : Type*} [TopologicalSpace Y] [MeasureSpace Y]
    [OpensMeasurableSpace Y] [Measure.IsOpenPosMeasure (volume : Measure Y)]
    {g : Y → ℝ} {y : Y} (hc : ContinuousAt g y) (hp : 0 < g y)
    {P : Y → Prop} (h : ∀ᶠ x in 𝓝 y, P x) :
    ∃ D : Set Y, MeasurableSet D ∧ (∀ x ∈ D, P x) ∧ 0 < ∫⁻ x in D, ENNReal.ofReal (g x) := by
  obtain ⟨c,hc₀,hc₁⟩ := exists_between hp
  obtain ⟨D,hD,ho,hy⟩ := mem_nhds_iff.mp (h.and (hc.eventually (lt_mem_nhds hc₁)))
  refine ⟨D,ho.measurableSet,fun x hx ↦ (hD hx).1,?_⟩
  have hm : 0 < volume D := ho.measure_pos volume ⟨y,hy⟩
  have hpos := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₀).ne' hm.ne'
  rw [← setLIntegral_const] at hpos
  exact hpos.trans_le (setLIntegral_mono' ho.measurableSet
    (fun x hx ↦ ENNReal.ofReal_le_ofReal (le_of_lt (hD hx).2)))

theorem positive_interior_mass {A : Set Surface} {x : Surface}
    (hx : x ∈ interior A) (hxE : x ∉ range exceptional) : regularMass L A ≠ 0 := by
  let f := achart V x
  let z := f.val x
  have hs : x ∈ f.val.source := mem_chart_source _ _
  have hz : z ∈ f.val.target := f.val.map_source hs
  have he : f.val.symm z = x := f.val.left_inv hs
  have hp := normalized_ambient_positive f hz (by rwa [he])
  have hd : 0 < surfaceDensity L f z :=
    mul_pos (by norm_num) (Complex.pos_iff.mp hp.det_pos).1
  have h : ∀ᶠ y in 𝓝 z, y ∈ f.val.target ∧ f.val.symm y ∈ interior A :=
    (f.val.open_target.eventually_mem hz).and ((f.val.symm.continuousAt hz).eventually
      (isOpen_interior.eventually_mem (by rw [he]; exact hx)))
  obtain ⟨D,hD,ha,hi⟩ := positive_patch (surfaceDensity_continuous L f hz) hd h
  intro hn
  exact hi.ne' ((regularMass_zero_iff L).mp hn (.surface f D hD ha))

theorem positive_curve_mass {A : Set Surface} {x : Surface}
    {e : OpenPartialHomeomorph Surface V} (he : e ∈ maximalAtlas J ω Surface)
    (hx : x ∈ e.source) (ha : x ∈ A) (hxE : x ∉ range exceptional)
    (hA : ∀ y ∈ e.source, y ∈ A ↔ e y 1 = 0) : regularMass L A ≠ 0 := by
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
  have hp := normalized_ambient_positive f ht (by rwa [f.val.left_inv hs,hi])
  obtain ⟨hc,hn⟩ := curveDensity_regular L he f hz hs
  have hd : 0 < curveDensity L e f ζ :=
    (positive_iff_posDef hp.isHermitian (metricMatrix_eval L f ht)).mpr hp _ hn
  have h : ∀ᶠ y in 𝓝 ζ, curveAxis y ∈ e.target ∧ e.symm (curveAxis y) ∈ f.val.source :=
    axis_continuous.continuousAt.eventually ((e.open_target.eventually_mem hz).and
      ((e.symm.continuousAt hz).eventually (f.val.open_source.eventually_mem hs)))
  obtain ⟨D,hD,haD,hpos⟩ := positive_patch hc hd h
  intro h0
  exact hpos.ne' ((regularMass_zero_iff L).mp h0 (.curve e he hA f D hD haD))

end KAWA.Ruled
