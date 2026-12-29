module

public import RuledAtlas
public import RuledCov
import all RuledOverlapMaps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Descent of the two local primitives to the punctured affine plane -/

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

private theorem fromPlane_tangent (i j k l : Bool) (p : V)
    (hi : p (baseSlot i) ≠ 0) (hk : p (baseSlot k) ≠ 0) (v : V) :
    fderiv ℂ ((chart k l).val ∘ (chart i j).val.symm) (fromPlane i j p)
      (fderiv ℝ (fromPlane i j) p v) = fderiv ℝ (fromPlane k l) p v := by
  have hs := (fromPlane_transition i j k l p hi hk).1
  have ht := (transition_smooth i j k l _ hs).differentiableAt (by simp)
  have he := (fromPlane_eventually i j k l p hi hk).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p (ht.restrictScalars ℝ)
    ((fromPlane_smooth i j p hi).differentiableAt (by simp)),
    ht.fderiv_restrictScalars ℝ] at he
  exact DFunLike.congr_fun he v

private def transCov (b : V → Cov) (g : V → V) : V → Cov :=
  fun p ↦ (b (g p)).comp (fderiv ℝ g p)

private theorem transCov_smooth {b : V → Cov} {g : V → V} {p : V}
    (hb : ContDiffAt ℝ ∞ b (g p)) (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (transCov b g) p :=
  (hb.comp p hg).clm_comp (hg.fderiv_right (by simp))

private theorem transCov_deriv {b : V → Cov} {g : V → V} {p : V}
    (hb : ContDiffAt ℝ ∞ b (g p)) (hg : ContDiffAt ℝ ∞ g p) (u v : V) :
    fderiv ℝ (transCov b g) p u v - fderiv ℝ (transCov b g) p v u =
      fderiv ℝ b (g p) (fderiv ℝ g p u) (fderiv ℝ g p v) -
      fderiv ℝ b (g p) (fderiv ℝ g p v) (fderiv ℝ g p u) := by
  have h1 := (transCov_smooth hb hg).differentiableAt (by simp)
  have h2 := hb.differentiableAt (by simp)
  have h3 := singleCov.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp
    (g p) h2
  have he := extDeriv_pullback (f := g) (𝕜 := ℝ) («ω» := singleCov ∘ b) (x := p)
    h3 hg (by simp)
  have eq : singleCov ∘ (transCov b g) =
      (fun x ↦ ((singleCov ∘ b) (g x)).compContinuousLinearMap (fderiv ℝ g x)) := by
    funext x
    ext y
    rfl
  rw [← singleCov_deriv h1,← singleCov_deriv h2,eq,he,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

private def pickIndex (p : V) : Bool := if p 0 = 0 then true else false

private theorem pick_ne (p : V) (hp : p ≠ 0) : p (baseSlot (pickIndex p)) ≠ 0 := by
  by_cases h : p 0 = 0
  · simp [pickIndex,h,baseSlot]
    intro hx
    apply hp
    ext i : 1
    fin_cases i
    · exact h
    · exact hx
  simp [pickIndex,h,baseSlot]

variable (w : ↥(closedForms 2 Surface)) (β : Bool → Bool → V → Cov)
  (hb : ∀ i j z, ContDiffAt ℝ ∞ (β i j) z)
  (hd : ∀ i j z u v, fderiv ℝ (β i j) z u v - fderiv ℝ (β i j) z v u =
    w.val (chart i j) z ![u,v])
  (hc : ∀ i j k z, (chart i j).val.symm z ∈ (chart k j).val.source → ∀ v,
    β i j z v = β k j ((chart k j).val ((chart i j).val.symm z))
      (fderiv ℂ ((chart k j).val ∘ (chart i j).val.symm) z v))

private def planeCov (j : Bool) : V → Cov :=
  fun p ↦ transCov (β (pickIndex p) j) (fromPlane (pickIndex p) j) p

include hc in
private theorem planeCov_at (i j : Bool) (p : V) (hi : p (baseSlot i) ≠ 0) :
    planeCov β j p = transCov (β i j) (fromPlane i j) p := by
  have hp : p ≠ 0 := fun h ↦ hi (congrFun h _)
  have hk := pick_ne p hp
  ext v
  unfold planeCov transCov
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    hc _ _ _ _ (fromPlane_transition (pickIndex p) j i j p hk hi).1,
    (fromPlane_transition (pickIndex p) j i j p hk hi).2,fromPlane_tangent _ _ _ _ p hk hi]

include hc in
private theorem planeCov_eventually (i j : Bool) (p : V) (hi : p (baseSlot i) ≠ 0) :
    planeCov β j =ᶠ[𝓝 p] transCov (β i j) (fromPlane i j) := by
  filter_upwards [(continuous_apply _).continuousAt.eventually_ne hi] with x hx
  exact planeCov_at β hc i j x hx

include hb hc in
private theorem planeCov_smooth (j : Bool) (p : V) (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (planeCov β j) p := by
  have hi := pick_ne p hp
  exact (transCov_smooth (hb _ _ _) (fromPlane_smooth _ j p hi)).congr_of_eventuallyEq
    (planeCov_eventually β hc _ j p hi)

include hb hd hc in
private theorem planeCov_deriv (i j : Bool) (p : V) (hi : p (baseSlot i) ≠ 0) (u v : V) :
    fderiv ℝ (planeCov β j) p u v - fderiv ℝ (planeCov β j) p v u =
      w.val (chart i j) (fromPlane i j p)
        ![fderiv ℝ (fromPlane i j) p u, fderiv ℝ (fromPlane i j) p v] := by
  rw [(planeCov_eventually β hc i j p hi).fderiv_eq,
    transCov_deriv (hb _ _ _) (fromPlane_smooth _ j p hi),hd]

include hb hd hc in
private theorem planeCov_closed (p : V) (hp : p ≠ 0) (u v : V) :
    fderiv ℝ (planeCov β false - planeCov β true) p u v =
    fderiv ℝ (planeCov β false - planeCov β true) p v u := by
  have hdif (j : Bool) := (planeCov_smooth β hb hc j p hp).differentiableAt (by simp)
  have hi := pick_ne p hp
  have ha := planeCov_deriv w β hb hd hc _ false p hi u v
  have ht := (fromPlane_transition _ false _ true p hi hi)
  rw [w.property.2.2 _ _ _ (by rw [target_eq]; trivial) ht.1,ht.2,
    fromPlane_tangent _ _ _ _ p hi hi,fromPlane_tangent _ _ _ _ p hi hi,
    ← planeCov_deriv w β hb hd hc _ true p hi u v] at ha
  rw [fderiv_sub (hdif false) (hdif true)]
  simp only [sub_apply]
  linarith

end KAWA.Ruled
