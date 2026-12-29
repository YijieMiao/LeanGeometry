module

public import ShiftBranch
import Mathlib.Util.AssertNoSorry

/-!
# Using the branch through potential evaluation on the same slab
-/

public section
namespace KAWA.LocalShift
open Set Filter
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 2000000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {α T : ℝ}
  {ι : Type*} [Fintype ι]

local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "D" => (potentialDomain s e K U α)
local notation "G" => (chartForcing s e K α)

assert_no_sorry KAWA.LocalShift.exists_shift_branch
#print axioms KAWA.LocalShift.exists_shift_branch

example (L : EU ≃L[ℝ] V)
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hcov : ∀ y, ∃ i ∈ s, y ∈ (e i).val.source ∧ (e i).val y ∈ interior (K i))
    (hα : 0 < α) (u : ↥D) (F : ↥D → ↥G) (D₀ : ↥D ≃L[ℝ] ↥G)
    (hF : ContDiffAt ℝ ∞ F u)
    (hd : ∀ z, ‖D₀.symm (fderiv ℝ F u z) - z‖ ≤ (1/2 : ℝ) * ‖z‖)
    (i : ↥s) (x : V) (hT : T < 1)
    (h : ∃ Ψ : EU × ↥D → ↥G, ContDiffAt ℝ ∞ Ψ (0,u) ∧
      (∀ w, Ψ (0,w) = F w) ∧
      ∀ᶠ y in 𝓝 ((0 : EU),u), Ψ y = F u → ∀ t ∈ Ico (0 : ℝ) 1,
        potentialValue y.2 ((e i).val.symm (L (L.symm x)), t) =
          potentialValue u ((e i).val.symm (L (L.symm x + y.1)), t)) :
    ∃ (b : V → ↥D) (Φ : V × ↥D → ↥G), b 0 = u ∧
      (fun w ↦ Φ (0,w)) =ᶠ[𝓝 u] F ∧ ContDiffAt ℝ ∞ Φ (0,u) ∧ ContinuousAt b 0 ∧
      ∀ᶠ a in 𝓝 0, Φ (a,b a) = Φ (0,b 0) ∧ ∀ t : ↥(Icc (0 : ℝ) T),
        potentialValue (b a) ((e i).val.symm x,t.val) =
          potentialValue u ((e i).val.symm (x+a),t.val) :=
  exists_shift_branch L ho hk hcov hα u F D₀ hF hd i x hT h

example (L : EU ≃L[ℝ] V)
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hcov : ∀ y, ∃ i ∈ s, y ∈ (e i).val.source ∧ (e i).val y ∈ interior (K i))
    (hα : 0 < α) (u : ↥D) (F : ↥D → ↥G) (D₀ : ↥D ≃L[ℝ] ↥G)
    (hF : ContDiffAt ℝ ∞ F u)
    (hd : ∀ z, ‖D₀.symm (fderiv ℝ F u z) - z‖ ≤ (1/2 : ℝ) * ‖z‖)
    (hT : T < 1)
    (h : ∀ i : ↥s, ∀ x ∈ interior (K i), ∃ Ψ : EU × ↥D → ↥G, ContDiffAt ℝ ∞ Ψ (0,u) ∧
      (∀ w, Ψ (0,w) = F w) ∧
      ∀ᶠ y in 𝓝 ((0 : EU),u), Ψ y = F u → ∀ t ∈ Ico (0 : ℝ) 1,
        potentialValue y.2 ((e i).val.symm (L (L.symm x)), t) =
          potentialValue u ((e i).val.symm (L (L.symm x + y.1)), t)) :
    ∀ i ∈ s,
      let v := fun p : V × ℝ ↦ potentialValue u ((e i).val.symm p.1,p.2)
      (∀ p ∈ interior (K i) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (fun y ↦ v (y,p.2)) p.1) ∧
      ∀ k, ContinuousOn (fun p : V × ℝ ↦ iteratedFDeriv ℝ k (fun y ↦ v (y,p.2)) p.1)
        (interior (K i) ×ˢ Icc 0 T) :=
  potential_spatial_jets_of_residual_shifts (T := T) hcov hα ho hk D₀ F u hF hd
    (fun i hi x hx => exists_shift_branch L ho hk hcov hα u F D₀ hF hd ⟨i,hi⟩ x hT
      (h ⟨i,hi⟩ x hx))

end KAWA.LocalShift
