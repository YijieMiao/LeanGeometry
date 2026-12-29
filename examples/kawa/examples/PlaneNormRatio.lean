module

public import PlaneAutomorphism
public import PlaneMetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Global potential for the projective action on Fubini–Study

The ratio of homogeneous squared norms is independent of scale. On an
overlap it is the ratio of the two affine weights multiplied by the
squared norm of a holomorphic unit.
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

@[expose] def normSum (v : W) : ℝ := ∑ k, Complex.normSq (v k)

theorem normSum_smul (a : ℂ) (v : W) :
    normSum (a • v) = Complex.normSq a * normSum v := by
  simp [normSum,Finset.mul_sum]

theorem normSum_lift (i : Fin 3) (z : V) : normSum (lift i z) = D z := by
  fin_cases i <;> simp [normSum,Fin.sum_univ_three,lift,Complex.normSq_eq_norm_sq,
    Ruled.ambientD,Ruled.baseD] <;> ring

theorem normSum_ratio (v : W) (hv : v ≠ 0) (k : Fin 3) (hk : v k ≠ 0) :
    normSum v = Complex.normSq (v k) * D ((chart k).val (mk ℂ v hv)) := by
  change normSum v = Complex.normSq (v k) * D (coords k (mk ℂ v hv))
  rw [coords_mk]
  fin_cases k <;>
    simp [normSum,Fin.sum_univ_three,entry,Ruled.ambientD,Ruled.baseD,
      Complex.normSq_eq_norm_sq] at hk ⊢ <;> field_simp <;> ring

/-- Logarithm of the ratio of the two homogeneous squared norms. -/
@[expose] def logRatio (F : W ≃ₗ[ℂ] W) (x : Space) : ℝ :=
  Real.log (normSum (F x.rep) / normSum x.rep)

theorem logRatio_mk (F : W ≃ₗ[ℂ] W) (v : W) (hv : v ≠ 0) :
    logRatio F (mk ℂ v hv) = Real.log (normSum (F v) / normSum v) := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep ℂ v hv
  rw [logRatio,← ha,Units.smul_def,map_smul,normSum_smul,normSum_smul,
    mul_div_mul_left _ _ (Complex.normSq_pos.mpr a.ne_zero).ne']

theorem logRatio_chart (F : W ≃ₗ[ℂ] W) (i k : Fin 3) (z : V)
    (h : automorphism F ((chart i).val.symm z) ∈ (chart k).val.source) :
    logRatio F ((chart i).val.symm z) =
      Real.log (Complex.normSq (F (lift i z) k)) +
      Real.log (D ((chart k).val (automorphism F ((chart i).val.symm z)))) -
      Real.log (D z) := by
  have hn := (transform_overlap F i k z).mp h
  have h₁ : F (lift i z) ≠ 0 := by simpa using lift_ne i z
  rw [chart_symm,logRatio_mk,normSum_lift,normSum_ratio _ h₁ k hn,automorphism_mk,
    Real.log_div (mul_ne_zero (Complex.normSq_pos.mpr hn).ne'
      (Ruled.ambientD_pos true _).ne') (Ruled.ambientD_pos true _).ne',
    Real.log_mul (Complex.normSq_pos.mpr hn).ne' (Ruled.ambientD_pos true _).ne']

theorem logRatio_eventually (F : W ≃ₗ[ℂ] W) (e f : Chart 2 Space) (z : V)
    (h : automorphism F (e.val.symm z) ∈ f.val.source) :
    ∃ g : V → ℂ, ContDiffAt ℂ ω g z ∧ g z ≠ 0 ∧
      logRatio F ∘ e.val.symm =ᶠ[𝓝 z] (fun y ↦ Real.log (Complex.normSq (g y))) +
        ((Real.log ∘ D) ∘ (f.val ∘ automorphism F ∘ e.val.symm)) - (Real.log ∘ D) := by
  obtain ⟨i,rfl⟩ := chart_cases e
  obtain ⟨k,rfl⟩ := chart_cases f
  have ht := (contDiff_pi.mp (transform_lift_smooth F i) k).contDiffAt (x := z)
  have hn := (transform_overlap F i k z).mp h
  refine ⟨_,ht,hn,?_⟩
  filter_upwards [ht.continuousAt.eventually_ne hn] with y hy
  exact logRatio_chart F i k y ((transform_overlap F i k y).mpr hy)

theorem logRatio_smooth (F : W ≃ₗ[ℂ] W) (e : Chart 2 Space) (z : V) :
    ContDiffAt ℝ ∞ (logRatio F ∘ e.val.symm) z := by
  let f := achart V (automorphism F (e.val.symm z))
  have h : automorphism F (e.val.symm z) ∈ f.val.source := mem_chart_source _ _
  obtain ⟨g,hg,hn,he⟩ := logRatio_eventually F e f z h
  have ht := (transform_smooth F e f z h).restrict_scalars ℝ
  have hp := (Ruled.log_ambientD_smooth true _).comp z (ht.of_le (by simp))
  exact (((contDiffAt_log_normSq hg hn).add hp).sub (Ruled.log_ambientD_smooth true z)
    ).congr_of_eventuallyEq he

@[expose] def automorphismPotential (F : W ≃ₗ[ℂ] W) :
    C^∞⟮𝓘(ℝ,V), Space; 𝓘(ℝ,ℝ), ℝ⟯ := by
  refine ⟨logRatio F,?_⟩
  intro x
  rw [contMDiffAt_iff_source,ModelWithCorners.range_eq_univ,contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt]
  exact logRatio_smooth F (achart V x) _

end KAWA.Plane
