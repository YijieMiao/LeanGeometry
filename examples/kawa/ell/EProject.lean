module

public import SmoothResidual
import all TimeShifts

/-! # The fixed-time projection on the full parabolic forcing norm -/

public section
noncomputable section
namespace KAWA.Elliptic
open Filter Set LeanGeometry
open scoped Topology Manifold ContDiff NNReal Matrix.Norms.Elementwise
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 480000
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "G" => (chartForcing s e K a)
local notation "D" => (potentialDomain s e K U a)
local notation "P" => ChartPoints s K
local notation "π" => (chartPoint (s := s) (K := K) e)
local notation "T" => (potentialTime (s := s) (e := e) (K := K) (U := U) (α := a))
local notation "τ" => (Subtype.mk 1 (right_mem_Icc.mpr zero_le_one) : ↥J)

/-- Restriction to the last slice followed by constant extension in time
is contractive, even at the original Hölder exponent. -/
theorem exists_slice (ha : 0 < a) :
    ∃ R : ↥G →L[ℝ] ↥G, (∀ f, ‖R f‖ ≤ ‖f‖) ∧
      ∀ f x t, (R f).val.1 (x,t) = f.val.1 (x,τ) := by
  let σ : ↥J → ↥J := fun _ ↦ τ
  have hσ : ∀ t r, |(σ t).val - (σ r).val| ≤ |t.val - r.val| := by
    intro t r
    simp [σ]
  choose g hg using (fun f : ↥G ↦ KAWA.shift_forcing ha σ hσ f)
  let L : ↥G →ₗ[ℝ] ↥G :=
    { toFun := g
      map_add' := by
        intro f h
        apply holderGraph.ext
        rintro ⟨x,t⟩
        change (g (f+h)).val.1 (x,t) = (g f).val.1 (x,t) + (g h).val.1 (x,t)
        rw [hg,hg,hg]
        rfl
      map_smul' := by
        intro c f
        apply holderGraph.ext
        rintro ⟨x,t⟩
        change (g (c • f)).val.1 (x,t) = c • (g f).val.1 (x,t)
        rw [hg,hg]
        rfl }
  have hL (f : ↥G) : ‖L f‖ ≤ ‖f‖ := by
    have hf := (holderGraph.norm_le_iff f (norm_nonneg _)).mp le_rfl
    apply (holderGraph.norm_le_iff (g f) (norm_nonneg _)).mpr
    constructor
    · rintro ⟨x,t⟩
      rw [hg]
      exact hf.1 _
    rintro ⟨i,p,q⟩
    dsimp only
    rw [hg,hg]
    exact KAWA.shifted_quotient ha σ hσ
      (fun r : ↥(J ×ˢ K i) ↦ f.val.1 ((e i).val.symm r.val.2, ⟨_, r.property.1⟩))
      (norm_nonneg f) (fun x y ↦ hf.2 ⟨i,x,y⟩) p q
  exact ⟨L.mkContinuous 1 (by simpa using hL),hL,hg⟩

/-- The scalar normalization variable as constant chart forcing. -/
theorem exists_unit_forcing : ∃ g : ↥G, ∀ q, g.val.1 q = 1 := by
  unfold chartForcing
  exact holderGraph.exists_of_bound (fun _ ↦ 1) (C := 1)
    (by simp) (by simp)

end KAWA.Elliptic
