module

public import ClassLifespan
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.VolumePushforward

/-! # Invariance of Kähler volume under holomorphic coordinate transport -/

public section
noncomputable section
namespace KAWA
open Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open scoped Topology ContDiff Manifold
attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (Fin n → ℂ) M] [ChartedSpace (Fin n → ℂ) N]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
set_option maxHeartbeats 1300000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

local notation "C" => 𝓘(ℂ,V)

theorem complex_local_smooth {g : M → N} (h : ContMDiff C C ω g) (x : M) :
    ContDiffAt ℂ ω (chartAt V (g x) ∘ g ∘ (chartAt V x).symm) (chartAt V x x) := by
  have he := (contMDiffAt_iff.mp (h x)).2
  rw [ModelWithCorners.range_eq_univ,contDiffWithinAt_univ] at he
  exact he

theorem real_from_complex {g : M → N} (h : ContMDiff C C ω g) :
    ContMDiff J J ∞ g := by
  intro x
  refine contMDiffAt_iff.mpr ⟨(h x).continuousAt,?_⟩
  rw [ModelWithCorners.range_eq_univ,contDiffWithinAt_univ]
  let L := euclideanModelEquiv n
  have h₁ := ((complex_local_smooth h x).of_le (m := ∞) (by simp)).restrict_scalars ℝ
  let f := chartAt V (g x) ∘ g ∘ (chartAt V x).symm
  have hc : ContDiffAt ℝ ∞ f (L.symm (L (chartAt V x x))) := by
    rw [L.symm_apply_apply]
    exact h₁
  exact L.contDiff.contDiffAt.comp _ (hc.comp _ L.symm.contDiff.contDiffAt)

@[expose] def realDiffeomorph (g : Diffeomorph C C M N ω) : Diffeomorph J J M N ∞ :=
  ⟨g.toEquiv,real_from_complex g.contMDiff,real_from_complex g.symm.contMDiff⟩

theorem real_mfderiv (g : Diffeomorph C C M N ω) (x : M) (u : TangentSpace J x) :
    (euclideanModelEquiv n).symm (mfderiv J J (realDiffeomorph g) x u) =
      fderiv ℂ (chartAt V (g x) ∘ g ∘ (chartAt V x).symm) (chartAt V x x)
        ((euclideanModelEquiv n).symm u) := by
  let L := euclideanModelEquiv n
  let f := chartAt V (g x) ∘ g ∘ (chartAt V x).symm
  let z := chartAt V x x
  have hf : DifferentiableAt ℂ f z := (complex_local_smooth g.contMDiff x).differentiableAt (by simp)
  have hh : DifferentiableAt ℂ f (L.symm (L z)) := by rw [L.symm_apply_apply]; exact hf
  have hd := L.toContinuousLinearMap.hasFDerivAt.comp (L z)
    ((hh.restrictScalars ℝ).hasFDerivAt.comp (L z) L.symm.toContinuousLinearMap.hasFDerivAt)
  have he : MDifferentiableAt J J (realDiffeomorph g) x :=
    ((realDiffeomorph g).contMDiff x).mdifferentiableAt (by simp)
  rw [mfderiv,ite_eq_left he,ModelWithCorners.range_eq_univ,fderivWithin_univ]
  change L.symm (fderiv ℝ
    (L.toContinuousLinearMap ∘ f ∘ L.symm) (L z) u) =
    fderiv ℂ f z (L.symm u)
  erw [hd.fderiv,hh.fderiv_restrictScalars ℝ,L.symm_apply_apply]

end KAWA
