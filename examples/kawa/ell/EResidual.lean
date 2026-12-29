module

public import EProject
public import ESeq

/-! # A strictly differentiable normalized elliptic operator on the graph -/

public section
noncomputable section
namespace KAWA.Elliptic
open Filter Set LeanGeometry
open scoped Topology Manifold ContDiff NNReal Matrix.Norms.Elementwise
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 480000

private theorem augmented_projection {E Y I S : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : E →L[ℝ] Y) (F : E → Y) (L : E ≃L[ℝ] Y)
    (hF : F 0 = 0) (hd : HasStrictFDerivAt F (L : E →L[ℝ] Y) 0)
    (ev : Y → I → S → ℝ) (t₀ : S)
    (hev : ∀ g b : Y, ∀ c : ℝ, ∀ x t, ev (g + c • b) x t = ev g x t + c * ev b x t)
    (R : Y →L[ℝ] Y) (hR : ∀ g x t, ev (R g) x t = ev g x t₀)
    (b : Y) (hb : ∀ x t, ev b x t = 1) :
    ∃ (H : (E × ℝ) → Y) (Q : (E × ℝ) →L[ℝ] Y),
      H 0 = 0 ∧ HasStrictFDerivAt H Q 0 ∧
      (∀ w x t, ev (H w) x t = ev (P w.1 - F w.1) x t₀ + w.2) ∧
      (∀ w x t, ev (Q w) x t = ev (P w.1 - L w.1) x t₀ + w.2) := by
  let A := ContinuousLinearMap.fst ℝ E ℝ
  let B := (ContinuousLinearMap.snd ℝ E ℝ).smulRight b
  let Q := R.comp ((P - L.toContinuousLinearMap).comp A) + B
  let H (w : E × ℝ) := R (P w.1 - F w.1) + B w
  have hf : HasStrictFDerivAt (fun v ↦ P v - F v)
      (P - L.toContinuousLinearMap) (A 0) := P.hasStrictFDerivAt.sub hd
  refine ⟨H,Q,?_,?_,?_,?_⟩
  · change R (P 0 - F 0) + B 0 = _
    rw [hF,map_zero,map_zero,sub_zero,map_zero,add_zero]
  · exact (R.hasStrictFDerivAt.comp (0 : E × ℝ)
      (hf.comp (0 : E × ℝ) A.hasStrictFDerivAt)).add B.hasStrictFDerivAt
  · intro w x t
    change ev (R (P w.1 - F w.1) + w.2 • b) x t = _
    rw [hev,hR,hb,mul_one]
  · intro w x t
    change ev (R (P w.1 - L w.1) + w.2 • b) x t = _
    rw [hev,hR,hb,mul_one]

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

/-- Project the nonlinear residual to the last time slice, retaining
the augmented constant. Both identities hold on every time slice. -/
theorem residual_slice (ha : 0 < a) (F : ↥D → ↥G) (L : ↥D ≃L[ℝ] ↥G)
    (hF : F 0 = 0) (hd : HasStrictFDerivAt F (L : ↥D →L[ℝ] ↥G) 0) :
    ∃ (H : (↥D × ℝ) → ↥G) (Q : (↥D × ℝ) →L[ℝ] ↥G),
      H 0 = 0 ∧ HasStrictFDerivAt H Q 0 ∧
      (∀ w x t, (H w).val.1 (x,t) = (T w.1 - F w.1).val.1 (x,τ) + w.2) ∧
      (∀ w x t, (Q w).val.1 (x,t) = (T w.1 - L w.1).val.1 (x,τ) + w.2) := by
  refine (exists_slice (e := e) (s := s) (K := K) ha).elim fun R hR ↦ ?_
  refine (exists_unit_forcing (s := s) (e := e) (K := K) (a := a)).elim fun b hb ↦ ?_
  exact augmented_projection T F L hF hd (fun g x t ↦ g.val.1 (x,t)) τ
    (fun _ _ _ _ _ ↦ rfl) R hR.2 b (fun x t ↦ hb (x,t))

end KAWA.Elliptic
