module

public import PlaneNormRatio
import Mathlib.Tactic.Abel

/-!
# Invariance of the Fubini–Study class under projective automorphisms

The pulled-back form is identified on every chart overlap by its action
on two tangent vectors. A global log-ratio potential witnesses the equality
of classes. No invariance of the metric as a tensor is asserted.
-/

public section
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

local notation "D" => Ruled.ambientD true

theorem localDDC_logRatio (F : W ≃ₗ[ℂ] W) (e f : Chart 2 Space) (z : V)
    (h : automorphism F (e.val.symm z) ∈ f.val.source) :
    localDDC (logRatio F ∘ e.val.symm) z =
      localDDC ((Real.log ∘ D) ∘ (f.val ∘ automorphism F ∘ e.val.symm)) z -
      localDDC (Real.log ∘ D) z := by
  obtain ⟨g,hg,hn,he⟩ := logRatio_eventually F e f z h
  have ht := (transform_smooth F e f z h).restrict_scalars ℝ
  have hp := (Ruled.log_ambientD_smooth true _).comp z (ht.of_le (by simp))
  have hq := contDiffAt_log_normSq hg hn
  rw [localDDC_congr he,localDDC_sub (g := (fun y ↦ Real.log (Complex.normSq (g y))) +
    ((Real.log ∘ D) ∘ (f.val ∘ automorphism F ∘ e.val.symm))) ((hq.add hp).of_le (by simp))
    ((Ruled.log_ambientD_smooth true z).of_le (by simp))]
  unfold localDDC
  rw [extDeriv_dC_add (hq.of_le (by simp)) (hp.of_le (by simp)),
    extDeriv_dC_log_normSq_zero hg hn,zero_add]

/-- A closed real form in the original Fubini–Study class. -/
@[expose] def transformedFS (F : W ≃ₗ[ℂ] W) : ↥(closedForms 2 Space) :=
  fubiniStudy + ddC 2 Space (automorphismPotential F)

theorem transformedFS_local (F : W ≃ₗ[ℂ] W) (e f : Chart 2 Space) (z : V)
    (h : automorphism F (e.val.symm z) ∈ f.val.source) :
    (transformedFS F).val e z =
      localDDC ((Real.log ∘ D) ∘ (f.val ∘ automorphism F ∘ e.val.symm)) z := by
  have hz : z ∈ e.val.target := by rw [target_eq];trivial
  change fubiniStudy.val e z + (ddC 2 Space (automorphismPotential F)).val e z = _
  rw [ddC_apply _ _ hz,fubiniStudy_local]
  change localDDC (Real.log ∘ D) z + localDDC (logRatio F ∘ e.val.symm) z = _
  rw [localDDC_logRatio F e f z h]
  abel

theorem transformedFS_pullback (F : W ≃ₗ[ℂ] W) (e f : Chart 2 Space) (z : V)
    (h : automorphism F (e.val.symm z) ∈ f.val.source) (u v : V) :
    (transformedFS F).val e z ![u,v] =
      fubiniStudy.val f (f.val (automorphism F (e.val.symm z)))
        ![fderiv ℂ (f.val ∘ automorphism F ∘ e.val.symm) z u,
          fderiv ℂ (f.val ∘ automorphism F ∘ e.val.symm) z v] := by
  rw [transformedFS_local F e f z h,fubiniStudy_local]
  exact extDeriv_dC_comp_complex ((Ruled.log_ambientD_smooth true _).of_le (by simp))
    ((transform_smooth F e f z h).of_le (by simp)) u v

theorem transformedFS_class (F : W ≃ₗ[ℂ] W) :
    classOf 2 Space (transformedFS F) = classOf 2 Space fubiniStudy :=
  (class_eq_iff _ _ _ _).mpr ⟨automorphismPotential F,rfl⟩

theorem transform_derivative_injective (F : W ≃ₗ[ℂ] W) (e f : Chart 2 Space) (z : V)
    (h : automorphism F (e.val.symm z) ∈ f.val.source) :
    Function.Injective (fderiv ℂ (f.val ∘ automorphism F ∘ e.val.symm) z) := by
  let g := f.val ∘ automorphism F ∘ e.val.symm
  let k := e.val ∘ automorphism F.symm ∘ f.val.symm
  have hz (y : V) : y ∈ e.val.target := by rw [target_eq];trivial
  have hb (y : V) (hy : automorphism F (e.val.symm y) ∈ f.val.source) :
      automorphism F.symm (f.val.symm (g y)) = e.val.symm y := by
    rw [← automorphism_symm]
    simp only [g,Function.comp_apply,f.val.left_inv hy,Homeomorph.symm_apply_apply]
  have hg : DifferentiableAt ℂ g z := (transform_smooth F e f z h).differentiableAt (by simp)
  have hk : DifferentiableAt ℂ k (g z) :=
    (transform_smooth F.symm f e (g z) (by rw [hb z h];exact e.val.map_target (hz z))
      ).differentiableAt (by simp)
  have he : k ∘ g =ᶠ[𝓝 z] id := by
    filter_upwards [((automorphism F).continuous.continuousAt.comp
      (e.val.continuousAt_symm (hz z))).tendsto.eventually (f.val.open_source.eventually_mem h)]
      with y hy
    change e.val (automorphism F.symm (f.val.symm (g y))) = y
    rw [hb y hy,e.val.right_inv (hz y)]
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z hk hg,(hasFDerivAt_id z).fderiv] at hd
  exact (show Function.LeftInverse (fderiv ℂ k (g z)) (fderiv ℂ g z) from
    fun v ↦ DFunLike.congr_fun hd v).injective

theorem transformedFS_kahler (F : W ≃ₗ[ℂ] W) : IsKahler (transformedFS F) := by
  intro e z _ u hu
  let f := achart V (automorphism F (e.val.symm z))
  have h : automorphism F (e.val.symm z) ∈ f.val.source := mem_chart_source _ _
  rw [transformedFS_pullback F e f z h,map_smul]
  exact fubiniStudy_kahler _ _ (by rw [target_eq];trivial) _
    ((map_ne_zero_iff _ (transform_derivative_injective F e f z h)).mpr hu)

end KAWA.Plane
