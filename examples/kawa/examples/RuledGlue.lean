module

public import RuledGlueCutoff
public import RuledCov
public import LeanGeometry.Geometry.Complex.ExactForms
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! # Gluing relative primitives on the two line bundles of Example 3.16 -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
local notation "Cov" => (V →L[ℝ] ℝ)
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

private theorem deriv_change (e f g : Chart 2 Surface) (z : V)
    (hf : e.val.symm z ∈ f.val.source) (hg : e.val.symm z ∈ g.val.source) (v : V) :
    fderiv ℂ (g.val ∘ f.val.symm) (f.val (e.val.symm z)) (fderiv ℂ (f.val ∘ e.val.symm) z v) =
      fderiv ℂ (g.val ∘ e.val.symm) z v := by
  have hz : z ∈ e.val.target := by rw [target_eq]; trivial
  have ht : f.val.symm ((f.val ∘ e.val.symm) z) ∈ g.val.source := by
    rw [Function.comp_apply,f.val.left_inv hf]
    exact hg
  have hd := (chart_change_contDiffAt e f hz hf).differentiableAt (by simp)
  have hd' := (chart_change_contDiffAt f g (f.val.map_source hf) ht).differentiableAt (by simp)
  have he : (g.val ∘ f.val.symm) ∘ (f.val ∘ e.val.symm) =ᶠ[𝓝 z] g.val ∘ e.val.symm := by
    filter_upwards [(e.val.continuousAt_symm hz).tendsto.eventually
      (f.val.open_source.eventually_mem hf)] with y hy
    simp only [Function.comp_apply,f.val.left_inv hy]
  rw [← he.fderiv_eq,fderiv_comp z hd' hd]
  rfl

private theorem deriv_identity (e : Chart 2 Surface) (z v : V) :
    fderiv ℂ (e.val ∘ e.val.symm) z v = v := by
  have he : e.val ∘ e.val.symm =ᶠ[𝓝 z] id := Eventually.of_forall
    fun _ ↦ e.val.right_inv (by rw [target_eq]; trivial)
  rw [he.fderiv_eq,fderiv_id]
  rfl

private def baseIndex (e : Chart 2 Surface) : Bool := by
  classical
  exact if param false false ![0,1] ∈ e.val.source then false else true

private theorem baseIndex_chart (i j : Bool) : baseIndex (chart i j) = i := by
  classical
  unfold baseIndex
  change (if param false false ![0,1] ∈ patch i j then false else true) = i
  rw [patch_iff]
  cases i <;> cases j <;> simp [direction,point,baseSlot,slot]

section Correct

variable (β : Bool → Bool → V → Cov)
  (hb : ∀ i j z, ContDiffAt ℝ ∞ (β i j) z)
  (hc : ∀ i j k z, (chart i j).val.symm z ∈ (chart k j).val.source → ∀ v,
    β i j z v = β k j ((chart k j).val ((chart i j).val.symm z))
      (fderiv ℂ ((chart k j).val ∘ (chart i j).val.symm) z v))
  (F : Surface → ℝ)
  (hF : ∀ i (z : V), z 1 ≠ 0 → ContDiffAt ℝ ∞ (F ∘ param i false) z)
  (hdF : ∀ i (z : V), z 1 ≠ 0 → ∀ v,
    fderiv ℝ (F ∘ param i false) z v =
      β i false z v - β i true ((chart i true).val ((chart i false).val.symm z))
        (fderiv ℂ ((chart i true).val ∘ (chart i false).val.symm) z v))

private def corrected (i j : Bool) : V → Cov :=
  β i j - fderiv ℝ (splitOverlap F i j)

include hb hF in
private theorem corrected_smooth (i j : Bool) (z : V) :
    ContDiffAt ℝ ∞ (corrected β F i j) z :=
  (hb i j z).sub ((splitOverlap_smooth F hF i j z).fderiv_right (by simp))

include hc hF in
private theorem corrected_same (i j k : Bool) (z : V)
    (h : (chart i j).val.symm z ∈ (chart k j).val.source) (v : V) :
    corrected β F i j z v = corrected β F k j ((chart k j).val ((chart i j).val.symm z))
      (fderiv ℂ ((chart k j).val ∘ (chart i j).val.symm) z v) := by
  have ht := (transition_smooth i j k j z h).differentiableAt (by simp)
  simp only [corrected,Pi.sub_apply,sub_apply]
  rw [hc i j k z h v,(splitOverlap_eq F i j k z h).fderiv_eq,
    fderiv_comp z ((splitOverlap_smooth F hF k j _).differentiableAt (by simp))
      (ht.restrictScalars ℝ),ht.fderiv_restrictScalars ℝ]
  rfl

include hdF hF in
private theorem corrected_across (i : Bool) (z : V)
    (h : (chart i false).val.symm z ∈ (chart i true).val.source) (v : V) :
    corrected β F i false z v =
      corrected β F i true ((chart i true).val ((chart i false).val.symm z))
        (fderiv ℂ ((chart i true).val ∘ (chart i false).val.symm) z v) := by
  have hz : z 1 ≠ 0 := by
    rw [overlap] at h
    cases i <;> simpa [direction,baseSlot,point,slot] using h
  have ht := (transition_smooth i false i true z h).differentiableAt (by simp)
  have hs := (splitOverlap_smooth F hF i true
    (((chart i true).val ∘ (chart i false).val.symm) z)).differentiableAt (by simp)
  simp only [corrected,Pi.sub_apply,sub_apply]
  rw [(splitOverlap_sub F i z h).fderiv_eq,
    fderiv_add (hs.comp z (ht.restrictScalars ℝ)) ((hF i z hz).differentiableAt (by simp)),
    fderiv_comp z hs (ht.restrictScalars ℝ),ht.fderiv_restrictScalars ℝ,
    add_apply,ContinuousLinearMap.comp_apply,hdF i z hz v]
  simp only [Function.comp_apply,ContinuousLinearMap.coe_restrictScalars']
  abel

include hc hdF hF in
private theorem corrected_forward (i k : Bool) (z : V)
    (h : (chart i false).val.symm z ∈ (chart k true).val.source) (v : V) :
    corrected β F i false z v =
      corrected β F k true ((chart k true).val ((chart i false).val.symm z))
        (fderiv ℂ ((chart k true).val ∘ (chart i false).val.symm) z v) := by
  have ht : (chart i false).val.symm z ∈ (chart i true).val.source := by
    rw [overlap] at h ⊢
    cases i <;> cases k <;> simp [direction,baseSlot,point,slot] at h ⊢ <;> tauto
  have hu : (chart i true).val.symm ((chart i true).val ((chart i false).val.symm z)) ∈
      (chart k true).val.source := by
    rw [(chart i true).val.left_inv ht]
    exact h
  rw [corrected_across β F hF hdF i z ht v,corrected_same β hc F hF i true k _ hu,
    (chart i true).val.left_inv ht,deriv_change _ _ _ _ ht h]

include hc hdF hF in
private theorem corrected_compat (i j k l : Bool) (z : V)
    (h : (chart i j).val.symm z ∈ (chart k l).val.source) (v : V) :
    corrected β F i j z v = corrected β F k l ((chart k l).val ((chart i j).val.symm z))
      (fderiv ℂ ((chart k l).val ∘ (chart i j).val.symm) z v) := by
  cases j <;> cases l
  · exact corrected_same β hc F hF i false k z h v
  · exact corrected_forward β hc F hF hdF i k z h v
  · have hs := (chart i true).val.map_target (show z ∈ (chart i true).val.target by
      rw [target_eq]; trivial)
    have hu : (chart k false).val.symm ((chart k false).val ((chart i true).val.symm z)) ∈
        (chart i true).val.source := by
      rw [(chart k false).val.left_inv h]
      exact hs
    rw [corrected_forward β hc F hF hdF k i _ hu,
      (chart k false).val.left_inv h,(chart i true).val.right_inv (by rw [target_eq]; trivial),
      deriv_change _ _ _ _ h hs,deriv_identity]
  · exact corrected_same β hc F hF i true k z h v

private def glueRaw : RawOneForm 2 Surface :=
  fun e ↦ singleCov ∘ corrected β F (baseIndex e) (fiberIndex e)

private theorem glueRaw_chart (i j : Bool) :
    glueRaw β F (chart i j) = singleCov ∘ corrected β F i j := by
  rw [glueRaw,baseIndex_chart,fiberIndex_chart]

include hb hc hdF hF in
private theorem glueRaw_mem : glueRaw β F ∈ smoothOneForms 2 Surface := by
  refine ⟨fun e z h ↦ (h (by rw [target_eq]; trivial)).elim,?_,?_⟩
  · intro e z _
    exact singleCov.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp z
      (corrected_smooth β hb F hF _ _ z)
  · intro e f z _ h v
    obtain ⟨i,j,rfl⟩ := chart_cases e
    obtain ⟨k,l,rfl⟩ := chart_cases f
    rw [glueRaw_chart,glueRaw_chart]
    exact corrected_compat β hc F hF hdF i j k l z h (v 0)

end Correct

/-- Relative one-form primitives on the two line bundles glue to a single smooth
global primitive whenever their difference has a scalar primitive on the overlap. -/
theorem glue_primitive
    (w : ↥(closedForms 2 Surface))
    (β : Bool → Bool → V → Cov)
    (hb : ∀ i j z, ContDiffAt ℝ ∞ (β i j) z)
    (hd : ∀ i j z u v, fderiv ℝ (β i j) z u v - fderiv ℝ (β i j) z v u =
      w.val (chart i j) z ![u,v])
    (hc : ∀ i j k z, (chart i j).val.symm z ∈ (chart k j).val.source → ∀ v,
      β i j z v = β k j ((chart k j).val ((chart i j).val.symm z))
        (fderiv ℂ ((chart k j).val ∘ (chart i j).val.symm) z v))
    (F : Surface → ℝ)
    (hF : ∀ i (z : V), z 1 ≠ 0 → ContDiffAt ℝ ∞ (F ∘ param i false) z)
    (hdF : ∀ i (z : V), z 1 ≠ 0 → ∀ v,
      fderiv ℝ (F ∘ param i false) z v =
        β i false z v - β i true ((chart i true).val ((chart i false).val.symm z))
          (fderiv ℂ ((chart i true).val ∘ (chart i false).val.symm) z v)) : IsExactForm w := by
  refine ⟨⟨glueRaw β F,glueRaw_mem β hb hc F hF hdF⟩,?_⟩
  intro e z _
  obtain ⟨i,j,rfl⟩ := chart_cases e
  change w.val (chart i j) z = extDeriv (glueRaw β F (chart i j)) z
  rw [glueRaw_chart]
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [show v = ![v 0,v 1] by funext k; fin_cases k <;> rfl,
    singleCov_deriv ((corrected_smooth β hb F hF i j z).differentiableAt (by simp)),
    ← hd i j z]
  have hg := splitOverlap_smooth F hF i j z
  have hh := hg.isSymmSndFDerivAt (by simp)
  rw [corrected,fderiv_sub ((hb i j z).differentiableAt (by simp))
    ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))]
  simp only [sub_apply,hh (v 0) (v 1)]
  abel

end KAWA.Ruled
