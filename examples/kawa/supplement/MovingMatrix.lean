module

public import ShiftCoordinates
public import MoveBackgroundTrial
public import ChartRecovery
import all CutoffError

/-!
# Positive matrices for the spatially shifted equation

Represent the background and the shifted Levi term on a single closed
cylinder. The real inverse-jet action takes place before the Levi
projection. The shift parameter is measured in real coordinates.
-/

public section
noncomputable section
namespace KAWA.LocalShift
open Set Filter LeanGeometry KAWA.Cutoff Matrix
open scoped NNReal Topology ContDiff Matrix.Norms.Elementwise ComplexOrder Manifold
open DifferentialGeometry.Analysis.Schauder

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxSynthPendingDepth 3

variable {n : ℕ} {ι : Type} [Fintype ι] {α : ℝ≥0}
local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "J" => Icc (0 : ℝ) 1
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
local notation "D" => (potentialDomain s e K U (α : ℝ))
variable {S ε : ℝ} {x : EU} {r R : ℝ≥0} {χ : EU → ℝ}
  {g : ℝ → ↥(closedForms n X)} {H : X × ℝ → ℝ}

/-- The moving background in one measuring chart, evaluated in the
original complex frame at the moved point. -/
@[expose] def movingMatrix (L : EU ≃L[ℝ] V) (c : Chart n X)
    (g : ℝ → ↥(closedForms n X)) (χ : EU → ℝ)
    (a : EU) (t : ℝ) (z : EU) : Mat :=
  metricMatrix (g t) c (L (shift χ a z))

/-- The Levi form of the inverse pullback written in terms of the real
jets of the variation before changing coordinates. -/
@[expose] def movingLevi {β : ℝ} (L : EU ≃L[ℝ] V) (c : Chart n X)
    (χ : EU → ℝ) (a : EU) (u : ↥(potentialDomain s e K U β)) (t : ℝ) (z : EU) : Mat :=
  let v := fun w => potentialValue u (c.val.symm (L w),t)
  leviJet L (recover χ a z (fderiv ℝ v z,fderiv ℝ (fderiv ℝ v) z))

theorem movingLevi_zero {β : ℝ} (L : EU ≃L[ℝ] V) (c : Chart n X)
    (χ : EU → ℝ) (u : ↥(potentialDomain s e K U β)) (t : ℝ) (z : EU) :
    movingLevi L c χ 0 u t z =
      chartLevi (fun y => potentialValue u (y,t)) c (L z) := by
  unfold movingLevi
  rw [recover_zero]
  exact leviJet_comp L ((fun y => potentialValue u (y,t)) ∘ c.val.symm) z

theorem movingLevi_off {β : ℝ} (L : EU ≃L[ℝ] V) (c : Chart n X)
    {χ : EU → ℝ} {z : EU} (hz : z ∉ tsupport χ)
    (a : EU) (u : ↥(potentialDomain s e K U β)) (t : ℝ) :
    movingLevi L c χ a u t z = movingLevi L c χ 0 u t z := by
  let v := fun w => potentialValue u (c.val.symm (L w),t)
  have he := (recover_of_notMem_tsupport hz a).trans (recover_zero χ z).symm
  exact congrArg (fun T => leviJet L (T (fderiv ℝ v z,fderiv ℝ (fderiv ℝ v) z))) he


theorem movingMatrix_zero (L : EU ≃L[ℝ] V) (c : Chart n X)
    (g : ℝ → ↥(closedForms n X)) (χ : EU → ℝ) (t : ℝ) (z : EU) :
    movingMatrix L c g χ 0 t z = metricMatrix (g t) c (L z) := by
  simp only [movingMatrix,shift,smul_zero,add_zero]

theorem shift_off {χ : EU → ℝ} {z : EU} (hz : z ∉ tsupport χ) (a : EU) :
    shift χ a z = z := by
  have h : χ z = 0 := not_not.mp (fun h => hz (subset_tsupport _ h))
  simp only [shift,h,zero_smul,add_zero]

end KAWA.LocalShift
