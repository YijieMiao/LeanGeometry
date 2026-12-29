module

public import SemiCutoff
import Mathlib.Util.AssertNoSorry
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Uniform cutoff clients for the local system

The delayed call tests the actual squared multiplier with an arbitrary
vector-valued field, including its initial trace, support, and the Hessian
identity on the inner closed ball. The spatial version also works at time zero.
-/

namespace KAWA.SemiCutoffClient
open Set Filter KAWA.Cutoff
open scoped NNReal Topology ContDiff
open DifferentialGeometry.Analysis.Schauder

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1024

assert_no_sorry KAWA.Cutoff.exists_semi_cutoff
#print axioms KAWA.Cutoff.exists_semi_cutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ρ R : ℝ≥0}

example (hr : ρ < R) (δ : ℝ≥0) :
    ∃ M : ℝ≥0, ∀ o : E, ∃ η d : ℝ → E → ℝ,
      ContDiff ℝ ∞ (Function.uncurry η) ∧ ContDiff ℝ ∞ (Function.uncurry d) ∧
      (∀ s, ContDiff ℝ ∞ (η s)) ∧
      (∀ s y, HasDerivAt (fun t => η t y) (d s y) s) ∧
      (∀ s, tsupport (η s) ⊆ Metric.ball o (R : ℝ)) ∧
      (∀ s y, η s y ∈ Icc (0 : ℝ) 1) ∧
      (δ = 0 → ∀ s, η s = η 0) ∧ (0 < δ → η 0 = 0) ∧
      (∀ s : ℝ, δ ≤ s → ∀ y ∈ Metric.closedBall o (ρ : ℝ), η s =ᶠ[𝓝 y] 1) ∧
      ∀ b : ℝ≥0, b ≤ 1 →
        (Controlled (1/2) M (cylinder o R b) (fun q => η q.time q.space) ∧
          LipschitzOnWith M (fun q => η q.time q.space) (cylinder o R b)) ∧
        (Controlled (1/2) M (cylinder o R b) (fun q => d q.time q.space) ∧
          LipschitzOnWith M (fun q => d q.time q.space) (cylinder o R b)) ∧
        (Controlled (1/2) M (cylinder o R b) (fun q => fderiv ℝ (η q.time) q.space) ∧
          LipschitzOnWith M (fun q => fderiv ℝ (η q.time) q.space) (cylinder o R b)) ∧
        (Controlled (1/2) M (cylinder o R b) (fun q => fderiv ℝ (fderiv ℝ (η q.time)) q.space) ∧
          LipschitzOnWith M (fun q => fderiv ℝ (fderiv ℝ (η q.time)) q.space)
            (cylinder o R b)) :=
  exists_semi_cutoff hr δ

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "V" => EuclideanSpace ℝ ι

example (hr : ρ < R) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ M : ℝ≥0, ∀ o : V, ∃ η : ℝ → V → ℝ, ∀ u : ℝ → V → F,
      let w := fun t y => (η t y)^2 • u t y
      w 0 = 0 ∧ (∀ t, tsupport (w t) ⊆ Metric.ball o (R : ℝ)) ∧
      (∀ t : ℝ, δ ≤ t → ∀ y ∈ Metric.closedBall o (ρ : ℝ),
        fderiv ℝ (fderiv ℝ (w t)) y = fderiv ℝ (fderiv ℝ (u t)) y) ∧
      ∀ b : ℝ≥0, b ≤ 1 →
        LipschitzOnWith M (fun q => fderiv ℝ (η q.time) q.space) (cylinder o R b) := by
  obtain ⟨M,hM⟩ := exists_semi_cutoff (E := V) hr δ
  refine ⟨M,?_⟩
  intro o
  obtain ⟨η,_,_,_,_,_,hs,_,_,hz,he,hb⟩ := hM o
  refine ⟨η,?_⟩
  intro u w
  refine ⟨?_,?_,?_,fun b h => (hb b h).2.2.1.2⟩
  · funext z
    simp [w,hz hδ]
  · intro t y hy
    by_contra h
    have h' : y ∉ tsupport (η t) := fun hη => h (hs t hη)
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hy
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h'] with z hz'
    simp [w,hz']
  · intro t ht y hy
    have h : w t =ᶠ[𝓝 y] u t := by
      filter_upwards [he t ht y hy] with z hz'
      simp [w,hz']
    exact (h.fderiv (𝕜 := ℝ)).fderiv_eq

example (hr : ρ < R) (o : V) :
    ∃ η : V → ℝ, ContDiff ℝ ∞ η ∧ tsupport η ⊆ Metric.ball o (R : ℝ) ∧
      ∀ y ∈ Metric.closedBall o (ρ : ℝ), η =ᶠ[𝓝 y] 1 := by
  obtain ⟨_,hM⟩ := exists_semi_cutoff (E := V) hr 0
  obtain ⟨η,_,_,_,hs,_,ht,_,_,_,he,_⟩ := hM o
  exact ⟨η 0,hs 0,ht 0,he 0 (by simp)⟩

end KAWA.SemiCutoffClient
