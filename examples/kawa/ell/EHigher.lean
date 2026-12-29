module

public import DifferentialGeometry.Analysis.Schauder.Elliptic.LegendreSystemHigherRegularity

/-! # Higher regularity of the linearized Euler–Lagrange system -/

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

/-- A smooth function of the gradient inherits all available local Hölder bounds. -/
private theorem coefficient {m : ℕ} (hm : 1 ≤ m) (ha : 0 < α) (hb : α < 1)
    (ho : IsOpen U) (hu : isLocallyHolderCkAlpha (m+1) α u U)
    (hΨ : ContDiff ℝ ∞ Ψ) (A B : P) :
    isLocallyHolderCkAlpha m α
      (fun x ↦ fderiv ℝ (fderiv ℝ Ψ) (fderiv ℝ u x) A B) U := by
  let H := fun y : P ↦ fderiv ℝ (fderiv ℝ Ψ) y A B
  have hD : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ Ψ)) :=
    (hΨ.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  have hH : ContDiff ℝ ∞ H :=
    (hD.clm_apply contDiff_const).clm_apply contDiff_const
  have h := ((isLocallyHolderCk_succ_iff_fderiv n W m α u U ho).1.mp hu).2
  exact isLocallyHolderCk_comp E P ℝ m α (fderiv ℝ u) H U univ ha hb.le ho
    isOpen_univ (mapsTo_univ _ _) (Or.inl hm) h.1 h.2
    (hH.of_le (by simp)).contDiffOn
    (isLocallyHolderCk_of_contDiffOn_succ P ℝ m α H univ ha hb.le isOpen_univ
      (hH.of_le (by simp)).contDiffOn)

/-- Bootstrapping a strong Legendre system along all coordinate derivatives
of a vector field. The field is assumed to have two derivatives with locally
Hölder second derivative. No bounds at higher orders are used as input. -/
theorem smooth_of_linearized_system (hn : 1 ≤ n) (ha : 0 < α) (hb : α < 1)
    (ho : IsOpen U) (hu : isLocallyHolderCkAlpha 2 α u U) (hΨ : ContDiff ℝ ∞ Ψ)
    (hl : 0 < lam) (he : ∀ x ∈ U, ∀ A : P,
      lam * ‖A‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ Ψ) (fderiv ℝ u x) A A)
    (hw : ∀ d : E, ∀ ζ : E → W, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U →
      (∫ x in U, fderiv ℝ (fderiv ℝ Ψ) (fderiv ℝ u x)
        (fderiv ℝ (fun y ↦ fderiv ℝ u y d) x) (fderiv ℝ ζ x)) = 0) :
    ContDiffOn ℝ ∞ u U := by
  have hu' : ∀ m : ℕ, 1 ≤ m → isLocallyHolderCkAlpha (m+1) α u U := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact hu
    | succ m hm ih =>
      have h := (isLocallyHolderCk_succ_iff_fderiv n W m α u U ho).2.mp ih
      refine (isLocallyHolderCk_succ_iff_fderiv n W (m+1) α u U ho).2.mpr
        ⟨h.1, fun k ↦ ?_⟩
      let e := EuclideanSpace.single k (1 : ℝ)
      have hzero : ContDiff ℝ ∞ (fun _ : E ↦ (0:ℝ)) := contDiff_const
      apply legendre_system_higher_regularity n l hn α ha hb m hm U lam
        (fun x ↦ fderiv ℝ (fderiv ℝ Ψ) (fderiv ℝ u x)) (fun _ ↦ 0)
        (fun x ↦ fderiv ℝ u x e) ho hl he (coefficient hm ha hb ho ih hΨ) _ (h.2 k)
      · intro ζ hz hc hs
        simpa using hw e ζ hz hc hs
      · intro A
        exact ⟨(hzero.of_le (by simp)).contDiffOn,
          isLocallyHolderCk_of_contDiffOn_succ E ℝ m α _ U ha hb.le ho
            (hzero.of_le (by simp)).contDiffOn⟩
  apply contDiffOn_infty.mpr
  intro m
  exact (hu' (m+1) (by omega)).1.of_le (by exact_mod_cast (show m ≤ m+1+1 by omega))

end KAWA.Elliptic
