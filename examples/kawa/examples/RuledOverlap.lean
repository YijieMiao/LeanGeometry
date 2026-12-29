module

public import RuledAtlas
public import RuledCov
import all RuledOverlapMaps
import all RuledOverlapForms
import RuledPunctured

/-! # A single potential for the overlap of the two line bundle neighborhoods -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped ContDiff Topology Manifold
local notation "V" => (Fin 2 → ℂ)
local notation "Cov" => (V →L[ℝ] ℝ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

private theorem fromPlane_left_tangent (i : Bool) (z : V) (hz : z 1 ≠ 0) (v : V) :
    fderiv ℝ (fromPlane i false) (planeMap i z) (fderiv ℝ (planeMap i) z v) = v := by
  have hi : planeMap i z (baseSlot i) ≠ 0 := by rwa [planeMap_slot]
  have he := (fromPlane_left_eventually i z hz).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z ((fromPlane_smooth i false _ hi).differentiableAt (by simp))
    ((planeMap_smooth i).differentiable (by simp) z), fderiv_id] at he
  exact DFunLike.congr_fun he v

variable (w : ↥(closedForms 2 Surface)) (β : Bool → Bool → V → Cov)
  (hb : ∀ i j z, ContDiffAt ℝ ∞ (β i j) z)
  (hd : ∀ i j z u v, fderiv ℝ (β i j) z u v - fderiv ℝ (β i j) z v u =
    w.val (chart i j) z ![u,v])
  (hc : ∀ i j k z, (chart i j).val.symm z ∈ (chart k j).val.source → ∀ v,
    β i j z v = β k j ((chart k j).val ((chart i j).val.symm z))
      (fderiv ℂ ((chart k j).val ∘ (chart i j).val.symm) z v))

include hb hd hc in
/-- The difference of the two chartwise primitives is exact on their common
domain. Both local expressions use the same function on the surface. -/
theorem overlap_primitive : ∃ F : Surface → ℝ,
    (∀ i z, z 1 ≠ 0 → ContDiffAt ℝ ∞ (F ∘ param i false) z) ∧
    (∀ i z, z 1 ≠ 0 → ∀ v, fderiv ℝ (F ∘ param i false) z v =
      β i false z v - β i true ((chart i true).val ((chart i false).val.symm z))
        (fderiv ℂ ((chart i true).val ∘ (chart i false).val.symm) z v)) := by
  have hs (x : V) (hx : x ≠ 0) :
      ContDiffAt ℝ ∞ (planeCov β false - planeCov β true) x :=
    (planeCov_smooth β hb hc false x hx).sub (planeCov_smooth β hb hc true x hx)
  obtain ⟨f,hf⟩ := punctured_smooth_primitive _ hs (planeCov_closed w β hb hd hc)
  have hp (i : Bool) (z : V) (hz : z 1 ≠ 0) : planeMap i z ≠ 0 := by
    intro h
    exact hz ((planeMap_slot i z).symm.trans (congrFun h _))
  refine ⟨f ∘ toPlane,?_,?_⟩
  · intro i z hz
    rw [Function.comp_assoc,toPlane_param]
    exact (hf _ (hp i z hz)).1.comp z (planeMap_smooth i).contDiffAt
  intro i z hz v
  have hi : planeMap i z (baseSlot i) ≠ 0 := by rwa [planeMap_slot]
  have hd' := (hf _ (hp i z hz)).2.comp z
    ((planeMap_smooth i).differentiable (by simp) z).hasFDerivAt
  rw [Function.comp_assoc,toPlane_param,hd'.fderiv,ContinuousLinearMap.comp_apply,
    Pi.sub_apply,planeCov_at β hc i false _ hi,planeCov_at β hc i true _ hi]
  simp only [transCov,sub_apply,ContinuousLinearMap.comp_apply]
  rw [← fromPlane_tangent i false i true _ hi hi,
    ← (fromPlane_transition i false i true _ hi hi).2,fromPlane_left_tangent i z hz,
    fromPlane_left i z hz]

end KAWA.Ruled
