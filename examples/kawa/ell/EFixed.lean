module

public import EInverse
public import EIteration
public import ERegular


/-! # The bounded elliptic preimages on the regular class -/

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
open scoped ComplexOrder
open KAWA.Mass
variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

variable [NeZero n] [ConnectedSpace X]

/-- The projected derivative admits bounded preimages of smooth
stationary forcings. The chosen preimages have smooth terminal values. -/
theorem fixed_inverse (hp : IsKahler p)
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < a) (hl : a < 1)
    (L : ↥D ≃L[ℝ] ↥G) (hL : (∀ v (b : P), (L v).val.1 (π b) =
      chartHeat (fun r : P ↦ metricMatrix p (e r.1) r.2.val.2) v b))
    (Q : (↥D × ℝ) →L[ℝ] ↥G)
    (hQ : ∀ w x t, (Q w).val.1 (x,t) = (T w.1 - L w.1).val.1 (x,τ) + w.2) :
    ∃ C : ℝ, 0 < C ∧ ∀ g, fixedData g → ∃ w, smoothEnd w ∧ Q w = g ∧ ‖w‖ ≤ C*‖g‖ := by
  refine (elliptic_inverse_bound hp hU hK hc ha hl L hL).elim fun C h ↦
    ⟨C,h.1,fun g hg ↦ ?_⟩
  refine hg.elim fun f hf ↦ (h.2 f g hf).elim fun u hu ↦ hu.elim fun v hv ↦
    hv.elim fun c hcv ↦ ?_
  have hτ (x : X) : v.val.1 (x,τ) = u x := (hcv.1 x τ).trans (one_mul _)
  refine ⟨(v,c),⟨u,hτ⟩,?_,hcv.2.2⟩
  apply holderGraph.ext
  rintro ⟨x,t⟩
  have ht : (T v - L v).val.1 (x,τ) = metricTrace hp (ddC n X u) x :=
    (heat_lift_eq hp hK hc L hL u v hcv.1 x τ).trans (one_mul _)
  exact (hQ (v,c) x t).trans ((congrArg (· + c) ht).trans ((hcv.2.1 x).trans (hf x t).symm))

end KAWA.Elliptic
