module

public import EFixed
public import EFormula

/-! # Local inversion on the closure of the regular potentials -/

public section
noncomputable section
namespace KAWA.Elliptic
open Filter Set LeanGeometry
open scoped Topology Manifold ContDiff NNReal Matrix.Norms.Elementwise
set_option maxHeartbeats 4700000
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

variable [NeZero n] [ConnectedSpace X]

/-- Local solvability for a full neighborhood in the forcing norm, on
the smooth stationary data in that neighborhood. The solution itself
is obtained in the graph closure and need not be a smooth iterate. -/
theorem solve_near (hp : IsKahler p)
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < a) (hl : a < 1) :
    ∀ᶠ g in 𝓝 (0 : ↥G), fixedData g → ∃ w : ↥D × ℝ,
      w ∈ closure {w | smoothEnd w} ∧ ∀ i : ↥s, ∀ z ∈ K i,
        let A := metricMatrix p (e i) z
        let M := A + chartLevi (fun x ↦ w.1.val.1 (x,τ)) (e i) z
        M.PosDef ∧ Real.log (M.det.re/A.det.re) = g.val.1 ((e i).val.symm z,τ) - w.2 := by
  have : CompleteSpace ↥D :=
    potentialDomain_complete hc ha (fun i ↦ (hU i).1) (fun i ↦ (hU i).2.1)
  refine (frozen_residual hp hU hK hc ha hl).elim fun F h ↦ h.elim fun L hL ↦ ?_
  refine (residual_slice ha F L hL.1 hL.2.1).elim fun H h ↦ h.elim fun Q hQ ↦ ?_
  have hinv := fixed_inverse hp hU hK hc ha hl L hL.2.2.1 Q hQ.2.2.2
  have hm := maps_regular hp hK hc F H hQ.2.2.1 hL.2.2.2
  have ht : Tendsto (fun w : ↥D × ℝ ↦ w.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have h := regular_image H Q hQ.1 hQ.2.1 smoothEnd fixedData smoothEnd_zero
    smoothEnd_add fixedData_sub hm hinv _ (ht.eventually hL.2.2.2)
  filter_upwards [h] with g hg hreg
  refine (hg hreg).elim fun w hw ↦ ⟨w,hw.2.1,fun i z hz ↦ ?_⟩
  have he : g.val.1 ((e i).val.symm z,τ) =
      (T w.1 - F w.1).val.1 ((e i).val.symm z,τ) + w.2 :=
    (congrArg (fun b : ↥G ↦ b.val.1 ((e i).val.symm z,τ)) hw.2.2.symm).trans
      (hQ.2.2.1 w _ τ)
  have hx := hw.1 i z hz
  exact ⟨hx.1,hx.2.symm.trans (eq_sub_of_add_eq he.symm)⟩

end KAWA.Elliptic
