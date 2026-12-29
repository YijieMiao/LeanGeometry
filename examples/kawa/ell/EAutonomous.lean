module

public import EDifferentiate
public import ETranslateTest

/-! # Smoothness for the autonomous system with constant forcing -/

public section
noncomputable section
namespace KAWA.Elliptic
open Set Filter MeasureTheory DifferentialGeometry.Analysis.Schauder
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 5

variable {n l : ℕ} {α ε lam : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "W" => EuclideanSpace ℝ (Fin l)
local notation "P" => (E →L[ℝ] W)
variable {U : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
  {Ψ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin l)) → ℝ}

/-- For a constant force, the weak equation linearizes to a homogeneous
system in each direction once the solution has two derivatives. -/
theorem linearize_autonomous (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hΨ : ContDiff ℝ ∞ Ψ) (g : W)
    (hw : ∀ ζ : E → W, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U →
      (∫ x in U, fderiv ℝ Ψ (fderiv ℝ u x) (fderiv ℝ ζ x)) = -(∫ x in U, ⟪ζ x,g⟫_ℝ))
    (d : E) (ζ : E → W) (hz : ContDiff ℝ 1 ζ) (hc : HasCompactSupport ζ)
    (hs : tsupport ζ ⊆ U) :
    (∫ x in U, fderiv ℝ (fderiv ℝ Ψ) (fderiv ℝ u x)
      (fderiv ℝ (fun y ↦ fderiv ℝ u y d) x) (fderiv ℝ ζ x)) = 0 := by
  let A := fun x ↦ fderiv ℝ Ψ (fderiv ℝ u x)
  have hD : ContDiff ℝ 1 (fderiv ℝ Ψ) := hΨ.fderiv_right (by simp)
  have hU : ContDiffOn ℝ 1 (fderiv ℝ u) U := hu.fderiv_of_isOpen ho (by norm_num)
  have hA : ContDiffOn ℝ 1 A U := hD.comp_contDiffOn hU
  refine Eq.trans (setIntegral_congr_fun ho.measurableSet ?_)
    (derivative_of_constant_pairing ho A hA (fderiv ℝ ζ) (hz.continuous_fderiv one_ne_zero)
      hc hs (fun _ hx ↦ fderiv_of_notMem_tsupport ℝ hx)
      (translated_test ho A g hw ζ hz hc hs) d)
  intro x hx
  have hdx := (hU.contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero
  have hsym := (hu.contDiffAt (ho.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  have he : fderiv ℝ (fun y ↦ fderiv ℝ u y d) x = fderiv ℝ (fderiv ℝ u) x d := by
    have ht := (ContinuousLinearMap.apply ℝ W d).hasFDerivAt.comp x hdx.hasFDerivAt
    refine ht.fderiv.trans ?_
    ext1 y
    exact hsym y d
  have hh := ((hD.differentiable one_ne_zero) (fderiv ℝ u x)).hasFDerivAt.comp x
    hdx.hasFDerivAt
  change _ = (fderiv ℝ ((fderiv ℝ Ψ) ∘ (fderiv ℝ u)) x d) (fderiv ℝ ζ x)
  dsimp only
  rw [he,hh.fderiv]
  rfl

/-- Smoothness of C¹,α solutions for autonomous strongly elliptic
Euler–Lagrange systems with constant forcing. Coercivity is needed only
on the indicated gradient ball. -/
theorem smooth_autonomous (hn : 1 ≤ n) (ha : 0 < α) (hb : α < 1) (ho : IsOpen U)
    (hΨ : ContDiff ℝ ∞ Ψ) (hl : 0 < lam)
    (he : ∀ A : P, ‖A‖ ≤ ε → ∀ B : P, lam * ‖B‖^2 ≤ fderiv ℝ (fderiv ℝ Ψ) A B B)
    (hu : isLocallyHolderCkAlpha 1 α u U) (hbnd : ∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ ε)
    (g : W)
    (hw : ∀ ζ : E → W, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U →
      (∫ x in U, fderiv ℝ Ψ (fderiv ℝ u x) (fderiv ℝ ζ x)) = -(∫ x in U, ⟪ζ x,g⟫_ℝ)) :
    ContDiffOn ℝ ∞ u U := by
  have hg : isLocallyHolderCkAlpha 0 α (fun _ : E ↦ g) U :=
    ⟨contDiffOn_const, isLocallyHolderCk_of_contDiffOn_succ E W 0 α _ U ha hb.le ho
      contDiffOn_const⟩
  have ht := eulerLagrange_isLocallyHolderC2_of_isLocallyHolderC1 n l hn α ha hb Ψ lam ε U u
    (fun _ ↦ g) hl ho hΨ he hu hbnd hg hw
  exact smooth_of_linearized_system hn ha hb ho ht hΨ hl (fun x hx ↦ he _ (hbnd x hx))
    (linearize_autonomous ho ht.1 hΨ g hw)

end KAWA.Elliptic
