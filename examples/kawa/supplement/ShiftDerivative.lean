module

public import LeanGeometry.Analysis.PDE.TranslationJets
public import LeanGeometry.KahlerRicciFlow.DomainRealization
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.NormNum

/-!
# Spatial jets from shifts of the unperturbed nonlinear residual

Agreement of the equation at zero shift with a fixed residual near a
solution identifies the partial derivative in the unknown. One relative
estimate for that residual suffices for all translation centers. For
potentials the time-curve evaluation is constructed in the graph norm.
-/

public section
noncomputable section
namespace LeanGeometry
open Set Filter
open scoped ContDiff Topology NNReal

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {T : ℝ}
  {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
local notation "J" => Icc (0 : ℝ) T

/-- A common relative estimate for the residual at the unshifted solution
implies all the centerwise partial derivative bounds for the parameter trick. -/
theorem spatial_jets_of_residual_shifts [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    {U : Set E} {u : E × ℝ → W} (D : Z ≃L[ℝ] Y) (F : Z → Y) (v : Z)
    (hF : ContDiffAt ℝ ∞ F v)
    (hd : ∀ z, ‖D.symm (fderiv ℝ F v z) - z‖ ≤ (1/2 : ℝ) * ‖z‖)
    (h : ∀ x ∈ U, ∃ (b : E → Z) (Φ : E × Z → Y) (L : Z →L[ℝ] C(↥J, W)),
      b 0 = v ∧ (fun w ↦ Φ (0,w)) =ᶠ[𝓝 v] F ∧ ContDiffAt ℝ ∞ Φ (0,v) ∧
      ContinuousAt b 0 ∧ ∀ᶠ a in 𝓝 0, Φ (a,b a) = Φ (0,b 0) ∧
        ∀ t : ↥J, L (b a) t = u (x+a,t.val)) :
    (∀ p ∈ U ×ˢ J, ContDiffAt ℝ ∞ (fun y ↦ u (y, p.2)) p.1) ∧
      ∀ k, ContinuousOn (fun p : E × ℝ ↦ iteratedFDeriv ℝ k (fun y ↦ u (y, p.2)) p.1)
        (U ×ˢ J) := by
  apply spatial_jets_of_implicit_translations D
  intro x hx
  obtain ⟨b,Φ,L,hb,he,hΦ,hc,heq⟩ := h x hx
  refine ⟨b,Φ,L,1/2,hc,hb.symm ▸ hΦ,by norm_num,?_,heq⟩
  let A := ContinuousLinearMap.inr ℝ E Z
  have hp : HasFDerivAt Φ (fderiv ℝ Φ (0,v)) (A v) :=
    (hΦ.differentiableAt (by simp)).hasFDerivAt
  have hf : HasFDerivAt (Φ ∘ A) (fderiv ℝ F v) v :=
    (hF.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq he
  have hA := (hp.comp v A.hasFDerivAt).unique hf
  intro z
  rw [hb]
  change ‖D.symm (((fderiv ℝ Φ (0,v)).comp A) z) - z‖ ≤ _
  rw [hA]
  simpa using hd z

end LeanGeometry

namespace KAWA
open Set Filter LeanGeometry
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1600000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {α T : ℝ}

local notation "V" => (Fin n → ℂ)
local notation "D" => (potentialDomain s e K U α)
local notation "G" => (chartForcing s e K α)
local notation "J" => Icc (0 : ℝ) T

open scoped BoundedContinuousFunction

private def base_values : ↥D →L[ℝ] ((X × ↥(Icc (0 : ℝ) 1)) →ᵇ ℝ) where
  toFun := fun u ↦ u.val.1
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl
  cont := continuous_subtype_val.fst

private def curve_eval (x : X) : ↥D →L[ℝ] C(↥J, ℝ) :=
  let g : C(↥J, X × ↥(Icc (0 : ℝ) 1)) :=
    ⟨fun t ↦ (x,projIcc 0 1 zero_le_one t.val),
      continuous_const.prodMk (continuous_projIcc.comp continuous_subtype_val)⟩
  let L := BoundedContinuousFunction.compContinuousCLM ℝ ℝ g
  let M := (ContinuousMap.linearIsometryBoundedOfCompact ↥J ℝ ℝ).symm.toContinuousLinearEquiv
  M.toContinuousLinearMap.comp (L.comp (base_values (s := s) (e := e) (K := K) (U := U) (α := α)))

/-- The residual estimate and a continuous branch of localized shifts imply
the spatial regularity required for recovery of the flow. -/
theorem potential_spatial_jets_of_residual_shifts
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < α) (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (L : ↥D ≃L[ℝ] ↥G) (F : ↥D → ↥G) (u : ↥D)
    (hF : ContDiffAt ℝ ∞ F u)
    (hd : ∀ z, ‖L.symm (fderiv ℝ F u z) - z‖ ≤ (1/2 : ℝ) * ‖z‖)
    (h : ∀ i ∈ s, ∀ x ∈ interior (K i),
      ∃ (b : V → ↥D) (Φ : V × ↥D → ↥G), b 0 = u ∧
        (fun w ↦ Φ (0,w)) =ᶠ[𝓝 u] F ∧ ContDiffAt ℝ ∞ Φ (0,u) ∧ ContinuousAt b 0 ∧
        ∀ᶠ a in 𝓝 0, Φ (a,b a) = Φ (0,b 0) ∧ ∀ t : ↥J,
          potentialValue (b a) ((e i).val.symm x,t.val) =
            potentialValue u ((e i).val.symm (x+a),t.val)) :
    ∀ i ∈ s,
      let v := fun p : V × ℝ ↦ potentialValue u ((e i).val.symm p.1, p.2)
      (∀ p ∈ interior (K i) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (fun y ↦ v (y, p.2)) p.1) ∧
      ∀ k, ContinuousOn (fun p : V × ℝ ↦ iteratedFDeriv ℝ k (fun y ↦ v (y, p.2)) p.1)
        (interior (K i) ×ˢ Icc 0 T) := by
  let : CompleteSpace ↥D := potentialDomain_complete hc ha ho hk
  intro i hi
  refine spatial_jets_of_residual_shifts (Z := ↥D) (Y := ↥G) (T := T) (U := interior (K i))
    (u := fun p : V × ℝ ↦ potentialValue u ((e i).val.symm p.1,p.2)) L F u hF hd ?_
  intro x hx
  refine (h i hi x hx).elim fun b H ↦ H.elim fun Φ hb ↦ ?_
  exact ⟨b,Φ,curve_eval (s := s) (K := K) (U := U) (e := e) (α := α) (T := T)
    ((e i).val.symm x),hb⟩

end KAWA
