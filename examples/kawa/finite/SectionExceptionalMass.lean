module

public import SectionSurfaceMass
public import SectionSurfaceTransition
public import RuledForms

/-! # Vanishing of the top-power mass of the exceptional curve

The exceptional section has empty interior. Every adapted regular curve
chart has tangent vector in the kernel of the pulled back Fubini–Study form.
The argument works pointwise on the entire measurable coordinate piece.
-/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter IsManifold
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
local notation "J" => 𝓘(ℂ, V)
open MeasureTheory Matrix
set_option maxHeartbeats 1150000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
open scoped ENNReal

private theorem affine_at_exceptional {x : Surface} (hx : x ∈ range exceptional)
    {f : Chart 2 Surface} (hf : x ∈ f.val.source) :
    ∃ i, f = chart i false := by
  obtain ⟨i,j,rfl⟩ := chart_cases f
  cases j
  · exact ⟨i,rfl⟩
  have hslot : (blowdown x).rep (slot i true) ≠ 0 := hf.2
  rw [range_exceptional] at hx
  have he := (center_iff _).mp (show blowdown x = center from hx)
  cases i
  · exact (hslot he.1).elim
  exact (hslot he.2).elim

/-- In the affine charts the second coordinate vanishes along the section.
It cannot vanish on an open set since its derivative is a projection. -/
theorem exceptional_interior_empty : interior (range exceptional) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  let f := achart V x
  have hf : x ∈ f.val.source := mem_chart_source _ _
  obtain ⟨i,he⟩ := affine_at_exceptional (interior_subset hx) hf
  rw [he] at hf
  let z := (chart i false).val x
  have hz : z ∈ (chart i false).val.target := (chart i false).val.map_source hf
  have hm : (chart i false).val.symm z ∈ interior (range exceptional) := by
    simpa only [z,(chart i false).val.left_inv hf] using hx
  let π : V →L[ℂ] ℂ := ContinuousLinearMap.proj 1
  have h : π =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
    filter_upwards [((chart i false).val.continuousAt_symm hz).tendsto.eventually
      (isOpen_interior.eventually_mem hm)] with y hy
    have hy' := interior_subset hy
    rw [range_exceptional] at hy'
    exact (exceptional_iff i y).mp hy'
  have hd := h.fderiv_eq (𝕜 := ℂ)
  rw [π.hasFDerivAt.fderiv,fderiv_const_apply] at hd
  exact one_ne_zero (show (1 : ℂ) = 0 from DFunLike.congr_fun hd ![0,1])

/-- The curve density vanishes for any adapted chart in the maximal
atlas, even when it is different from the ambient chart. -/
theorem exceptional_density_zero_of_entry {q : ↥(closedForms 2 Surface)}
    (hentry : ∀ (i : Bool) (z : V), z 1 = 0 → metricMatrix q (chart i false) z 0 0 = 0)
    {e : OpenPartialHomeomorph Surface V}
    (he : e ∈ maximalAtlas J ω Surface)
    (hA : ∀ y ∈ e.source, y ∈ range exceptional ↔ e y 1 = 0)
    (f : Chart 2 Surface) {ζ : ℂ} (hz : curveAxis ζ ∈ e.target)
    (hx : e.symm (curveAxis ζ) ∈ f.val.source) :
    curveDensity q e f ζ = 0 := by
  have hm (y : V) (hy : y ∈ e.target) (hy' : y 1 = 0) : e.symm y ∈ range exceptional := by
    apply (hA _ (e.map_target hy)).mpr
    rwa [e.right_inv hy]
  have hξ := hm _ hz rfl
  obtain ⟨i,rfl⟩ := affine_at_exceptional hξ hx
  let f := chart i false
  let z := f.val (e.symm (curveAxis ζ))
  have hz₁ : z 1 = 0 := by
    apply (exceptional_iff i z).mp
    rw [range_exceptional] at hξ
    change blowdown (f.val.symm (f.val (e.symm (curveAxis ζ)))) = center
    rw [f.val.left_inv hx]
    exact hξ
  let v := curveVector e f ζ
  have hv : v 1 = 0 := surface_transition_exceptional he i hz hx rfl
    ((e.open_target.eventually_mem hz).mono hm)
  change q.val (chart i false) z ![v,Complex.I • v] = 0
  rw [metricMatrix_eval _ _ (f.val.map_source hx)]
  have he₀ : metricMatrix q f (f.val (e.symm (curveAxis ζ))) 0 0 = 0 := hentry i z hz₁
  simp [mulVec,dotProduct,Fin.sum_univ_two,hv,he₀]

/-- Vanishing of the tangential coefficient suffices for zero mass. -/
theorem exceptional_zero_mass_of_entry {q : ↥(closedForms 2 Surface)}
    (hentry : ∀ (i : Bool) (z : V), z 1 = 0 → metricMatrix q (chart i false) z 0 0 = 0) :
    regularMass q (range exceptional) = 0 := by
  apply (regularMass_zero_iff _).mpr
  intro p
  cases p with
  | surface f D hD h =>
    have hd : D = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro z hz
      have hn := (h z hz).2
      rw [exceptional_interior_empty] at hn
      exact hn
    simp [RegularPiece.mass,hd]
  | curve e he hA f D hD h =>
    rw [RegularPiece.mass]
    refine (setLIntegral_congr_fun (g := fun _ ↦ 0) hD ?_).trans (by simp)
    intro ζ hζ
    dsimp only
    rw [exceptional_density_zero_of_entry hentry he hA f (h ζ hζ).1 (h ζ hζ).2,ENNReal.ofReal_zero]

private theorem ambient_entry (i : Bool) (z : V) (hz : z 1 = 0) :
    metricMatrix ((2 * Real.pi)⁻¹ • ambientForm) (chart i false) z 0 0 = 0 := by
  rw [metricMatrix_smul,metricMatrix_ambientForm,Matrix.smul_apply,ambientM_exc z hz,smul_zero]

/-- The curve density vanishes for any adapted chart in the maximal
atlas, even when it is different from the ambient chart. -/
theorem exceptional_density_zero {e : OpenPartialHomeomorph Surface V}
    (he : e ∈ maximalAtlas J ω Surface)
    (hA : ∀ y ∈ e.source, y ∈ range exceptional ↔ e y 1 = 0)
    (f : Chart 2 Surface) {ζ : ℂ} (hz : curveAxis ζ ∈ e.target)
    (hx : e.symm (curveAxis ζ) ∈ f.val.source) :
    curveDensity ((2 * Real.pi)⁻¹ • ambientForm) e f ζ = 0 := by
  exact exceptional_density_zero_of_entry ambient_entry he hA f hz hx

/-- KAWA (2.4) for the exceptional section of Example 3.16 and the
normalized pullback hyperplane representative. -/
theorem exceptional_zero_mass :
    regularMass ((2 * Real.pi)⁻¹ • ambientForm) (range exceptional) = 0 := by
  exact exceptional_zero_mass_of_entry ambient_entry

end KAWA.Ruled
