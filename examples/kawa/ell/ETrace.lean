module

public import ELift
public import SmoothResidual
public import YLinear

/-! # The heat operator on a linear time lift -/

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

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- Evaluating the frozen heat operator on a linear time lift gives the
spatial datum minus time times its complex Laplacian. -/
theorem chartHeat_time_mul (hp : IsKahler p)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (u : FunR) (v : ↥D) (hv : ∀ x (t : ↥J), v.val.1 (x,t) = t.val * u x) (q : P) :
    chartHeat (fun r : P ↦ metricMatrix p (e r.1) r.2.val.2) v q =
      u (π q).1 - q.2.val.1 * metricTrace hp (ddC n X u) (π q).1 := by
  have he : (fun x ↦ potentialValue v (x,q.2.val.1)) = ⇑(q.2.val.1 • u) := by
    funext x
    unfold potentialValue
    dsimp only
    rw [projIcc_of_mem _ q.2.property.1]
    exact hv x ⟨q.2.val.1,q.2.property.1⟩
  have hz := (hK q.1).2 q.2.property.2
  have h := complexLaplacian_apply hp (q.2.val.1 • u) (e q.1) hz
  rw [map_smul, complexLaplacian_eq_trace] at h
  unfold chartHeat
  refine congrArg₂ (· - ·) (potentialTime_eq_of_time_mul u v hv (π q).1 (π q).2) ?_
  rw [he, chartLevi, ← h]
  rfl

end KAWA.Elliptic
