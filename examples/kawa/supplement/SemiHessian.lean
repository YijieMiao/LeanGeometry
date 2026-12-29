module

public import SemiResidual

/-!
# Nonlinear local estimate without an input Hölder bound on the gradient

For a squared cutoff, the scaled source is a smooth function of bounded
data and the first derivative multiplied by one power of the cutoff.
In particular this covers a variable quadratic polynomial in the gradient.
All real spatial Hessian components are estimated up to both time faces.
-/

public section
noncomputable section
namespace KAWA.Cutoff
open Set Filter Matrix
open scoped NNReal ENNReal Topology Matrix.Norms.Elementwise
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean

set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
local notation "EU" => EuclideanSpace ℝ n
local notation "M" => Matrix n n ℝ
local notation "J(" t ")" => Icc (0 : ℝ) (t : ℝ)
local notation "Q(" t ")" => parabolicCylinder J(t) (univ : Set EU)
local notation "H(" u "," t "," x ")" => fderiv ℝ (fderiv ℝ (u t)) x
local notation "V(" χ "," u ")" => (fun t y ↦ (χ t y : ℝ)^2 • u t y)

/-- Local system with a smooth source after rescaling the gradient.
The tolerance is chosen before every cutoff bound. The conclusion controls
the full spatial Hessian and the parabolic Lipschitz norm of the gradient
of the localized field. -/
theorem squared_system_hessian (K : Set M) (hk : IsCompact K)
    (hK : ∀ A ∈ K, A.PosDef) (P : Z × (EU →L[ℝ] F) → F) (hP : ContDiff ℝ 1 P) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ B : ℝ≥0, ∃ H : ℝ≥0,
    ∀ (x : EU) (R T : ℝ≥0), 0 < T → T ≤ 1 →
    ∀ A ∈ K, ∀ (a : ℝ → EU → M) (χ c : ℝ → EU → ℝ) (u f : ℝ → EU → F)
      (y : ParabolicPoint EU → Z),
      let S := cylinder x R T
      let v := V(χ,u)
      (∀ p ∈ S, (a p.time p.space).PosDef) →
      (∀ p ∈ S, ∀ i j, |a p.time p.space i j| ≤ B) →
      (∀ i j, Controlled (1/2) D S (fun p ↦ a p.time p.space i j - A i j)) →
      (∀ z ∈ Metric.closedBall x (R : ℝ), v 0 z = 0) →
      (∀ t ∈ J(T), tsupport (v t) ⊆ Metric.ball x (R : ℝ)) →
      ContinuousOn (fun p : ParabolicPoint EU ↦ v p.time p.space) S →
      ContinuousOn (fun p : ℝ × EU ↦ (H(v,p.1,p.2),
        derivWithin (fun t ↦ v t p.2) J(T) p.1)) (J(T) ×ˢ Metric.closedBall x (R : ℝ)) →
      (∀ p ∈ S, ContDiffAt ℝ 2 (χ p.time) p.space ∧ ContDiffAt ℝ 2 (u p.time) p.space ∧
        HasDerivWithinAt (fun t ↦ χ t p.space) (c p.time p.space) J(T) p.time ∧
        HasDerivWithinAt (fun t ↦ u t p.space)
          (matrixLap (a p.time p.space) H(u,p.time,p.space) + f p.time p.space) J(T) p.time) →
      (∀ p ∈ S, χ p.time p.space ^ 2 • f p.time p.space =
        P (y p,χ p.time p.space • fderiv ℝ (u p.time) p.space)) →
      Controlled (1/2) B S (lowerData y a χ c u) →
      (∀ p ∈ S, χ p.time p.space ∈ Icc (0 : ℝ) 1) →
      (∀ p ∈ S, ‖fderiv ℝ (χ p.time) p.space‖ ≤ B) →
      (∀ p ∈ S, ‖u p.time p.space‖ ≤ B) →
      (∀ p ∈ S, ‖fderiv ℝ (u p.time) p.space‖ ≤ B) →
      LipschitzOnWith B (fun p ↦ χ p.time p.space) S →
      LipschitzOnWith B (fun p ↦ fderiv ℝ (χ p.time) p.space) S →
      LipschitzOnWith B (fun p ↦ u p.time p.space) S →
      LipschitzOnWith H (fun p ↦ fderiv ℝ (v p.time) p.space) Q(T) ∧
      Controlled (1/2) H S (fun p ↦ H(v,p.time,p.space)) := by
  obtain ⟨D,hD,h⟩ := uniform_sublinear_hessian K hk hK
  refine ⟨D,hD,?_⟩
  intro B
  obtain ⟨C,hC⟩ := fullResidual_bound P hP B
  obtain ⟨J₀,hJ⟩ := h B C
  refine ⟨J₀,?_⟩
  intro x R T hT hT' A hA a χ c u f y S v hap hab had hz hs hcont hjet he hP' hd hc hD' hu hDu hχ hχ' hU
  let q := fun t z ↦ fullResidual P (lowerData y a χ c u (parabolicPoint t z),
    χ t z • fderiv ℝ (u t) z)
  have hq (p) (hp : p ∈ S) :
      ContDiffAt ℝ 2 (v p.time) p.space ∧ HasDerivWithinAt (fun t ↦ v t p.space)
        (matrixLap (a p.time p.space) H(v,p.time,p.space) + q p.time p.space) J(T) p.time := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := he p hp
    refine ⟨(h₁.pow 2).smul h₂,?_⟩
    have ht := squared_cutoff_equation a χ u f h₁ h₂ h₃ h₄
    rw [add_assoc, hP' p hp] at ht
    exact ht
  refine hJ x R T hT hT' A hA a hap hab had v q hz hs hcont hq ?_ ?_
  · apply hjet.congr
    rintro ⟨t,z⟩ hp
    refine Prod.ext ?_ ?_
    · rfl
    exact ((hq (parabolicPoint t z) hp).2.derivWithin
      (uniqueDiffOn_Icc (show (0 : ℝ) < T by exact_mod_cast hT) t hp.1)).symm
  · intro L hL
    have hg (p) (hp : p ∈ S) := And.intro
      ((he p hp).1.differentiableAt (by norm_num))
      ((he p hp).2.1.differentiableAt (by norm_num))
    exact hC S y a χ c u hd hg hc hD' hu hDu hχ hχ' hU L hL

end KAWA.Cutoff
