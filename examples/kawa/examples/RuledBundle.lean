module

public import RuledHomotopy
public import RuledVertical
public import RuledSectionPrimitive
import Mathlib.Tactic.Linarith

/-! # Relative de Rham primitives on the two line bundles of the blowup -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


open MeasureTheory
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "P" => OnePoint ℂ

theorem bundle_primitive (w : ↥(closedForms 2 Surface)) (j : Bool)
    (hw : classOf 1 P (restrictForm j w) = 0) :
    ∃ β : Bool → V → Cov, (∀ i z, ContDiffAt ℝ ∞ (β i) z) ∧
      (∀ i z u v, fderiv ℝ (β i) z u v - fderiv ℝ (β i) z v u =
        w.val (chart i j) z ![u,v]) ∧
      ∀ i k z, (chart i j).val.symm z ∈ (chart k j).val.source → ∀ v,
        β i z v = β k ((chart k j).val ((chart i j).val.symm z))
          (fderiv ℂ ((chart k j).val ∘ (chart i j).val.symm) z v) := by
  obtain ⟨γ,hγ,hd,hc⟩ := section_primitive w j hw
  have hs (i : Bool) : ContDiff ℝ ∞ (w.val (chart i j)) :=
    contDiff_iff_contDiffAt.mpr fun z ↦ (w.property.2.1 (chart i j) z (by
      rw [target_eq]; trivial)).1
  have he (i : Bool) (z : V) : extDeriv (w.val (chart i j)) z = 0 :=
    (w.property.2.1 (chart i j) z (by rw [target_eq]; trivial)).2.1
  let B := fun i ↦ homotopy (w.val (chart i j)) horizontal vertical
  have hb (i : Bool) : ContDiff ℝ ∞ (B i) := homotopy_smooth (hs i) _ _
  refine ⟨fun i ↦ γ i + B i,fun i z ↦ ((hγ i).add (hb i)).contDiffAt,?_,?_⟩
  · intro i z u v
    rw [fderiv_add ((hγ i).differentiable (by simp) z) ((hb i).differentiable (by simp) z)]
    simp only [add_apply]
    have h := homotopy_d (hs i) (he i) horizontal vertical z u v
    simp only [horizontal_add_vertical,ContinuousLinearMap.id_apply,horizontal_apply] at h
    unfold B
    linarith only [hd i z u v,h]
  intro i k z hz v
  simp only [Pi.add_apply,add_apply,hc i k z hz v,B,homotopy_eval (hs i),homotopy_eval (hs k)]
  congr 1
  exact integral_congr_ae (Eventually.of_forall (kernel_change w i j k z hz v))

end KAWA.Ruled
