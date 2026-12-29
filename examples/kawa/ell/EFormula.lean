module

public import SmoothResidual
public import YLinear

/-! # Freezing the Kähler background and evaluating at the last time -/

public section
noncomputable section
namespace KAWA.Elliptic
open Filter Set LeanGeometry
open scoped Topology Manifold ContDiff NNReal Matrix.Norms.Elementwise
set_option maxHeartbeats 5600000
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
open scoped ComplexOrder
open KAWA.Mass
variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- The time-independent reference metric is allowed at every point of
the path. All spatial chart equations use one common neighborhood. -/
theorem frozen_residual (hp : IsKahler p)
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < a) (hl : a < 1) :
    ∃ (F : ↥D → ↥G) (L : ↥D ≃L[ℝ] ↥G), F 0 = 0 ∧
      HasStrictFDerivAt F (L : ↥D →L[ℝ] ↥G) 0 ∧
      (∀ v (b : P), (L v).val.1 (π b) =
      chartHeat (fun r : P ↦ metricMatrix p (e r.1) r.2.val.2) v b) ∧
      (∀ᶠ v in 𝓝 (0 : ↥D), ∀ i : ↥s, ∀ z ∈ K i,
        let A := metricMatrix p (e i) z
        let M := A + chartLevi (fun x ↦ v.val.1 (x,τ)) (e i) z
        M.PosDef ∧ (T v - F v).val.1 ((e i).val.symm z,τ) = Real.log (M.det.re/A.det.re)) := by
  have hw : SmoothMetricFamily (fun _ ↦ p) 2 := by
    intro j t y _ hy
    exact ⟨fun q ↦ metricMatrix p j q.2,
      (metricMatrix_smooth p j hy).comp (f := Prod.snd) (t,y) contDiffAt_snd, EventuallyEq.rfl⟩
  refine (hw.exists_smooth_heat_residual (by norm_num) (fun _ _ ↦ hp)
    hU hK hc ha hl).elim fun F h ↦ h.elim fun L h ↦ ?_
  refine ⟨F,L,h.1,h.2.1,h.2.2.1,?_⟩
  filter_upwards [h.2.2.2] with v hv i z hz
  let b : P := ⟨i,⟨(1,z),right_mem_Icc.mpr zero_le_one,hz⟩⟩
  have h1 := hv.2 b
  have he : (fun x ↦ potentialValue v (x,b.2.val.1)) = fun x ↦ v.val.1 (x,τ) := by
    funext x
    unfold potentialValue
    dsimp only
    rw [projIcc_of_mem _ b.2.property.1]
  rw [he] at h1
  exact ⟨h1.1,(congrArg ((T v).val.1 (π b) - ·) h1.2).trans (sub_sub_cancel _ _)⟩

end KAWA.Elliptic
