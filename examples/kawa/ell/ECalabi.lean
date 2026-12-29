module

public import ELower
public import EMax
public import LeanGeometry.KahlerRicciFlow.CalabiDerivative

/-! # The elliptic Calabi estimate on the full path -/

public section
noncomputable section
namespace KAWA.Elliptic
open KAWA.Yau
open KAWA.Mass
open Filter Set Matrix
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder Matrix.Norms.Elementwise
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Tns" => (Fin n → Mat)

variable [NeZero n] [ConnectedSpace X]

/-- The third-order Calabi estimate, uniform in the parameter, scale
factor and potential. The estimate needs no higher regularity assumption
on families and no normalization of the potential. -/
theorem path_calabi (hp : IsKahler p) (F : FunR) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℝ, 0 < k →
      ∀ (u : FunR) (q : ↥(closedForms n X)) (hq : IsKahler q), q = p + ddC n X u →
      (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
      ∀ x, calabiFunction hp hq x ≤ C := by
  obtain ⟨A,hA,hl⟩ := path_calabi_lower hp F
  obtain ⟨C,hC,h⟩ := calabi_max_bound hp F hA
  exact ⟨C,hC,fun s hs k hk u q hq hu he ↦
    h s hs k hk u q hq hu he (hl s hs k hk u q hq hu he)⟩

/-- The spatial first derivative of the perturbed real form on every
compact subchart. In particular the constant does not depend on the
normalization of the solution or the mass multiplier. -/
theorem path_metric_first (hp : IsKahler p) (F : FunR)
    (e : Chart n X) {K : Set V} (hK : IsCompact K) (ht : K ⊆ e.val.target) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℝ, 0 < k →
      ∀ (u : FunR) (q : ↥(closedForms n X)) (_hq : IsKahler q), q = p + ddC n X u →
      (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
      ∀ z ∈ K, ‖iteratedFDeriv ℝ 1 (q.val e) z‖ ≤ C := by
  obtain ⟨B,_,hb⟩ := path_calabi hp F
  obtain ⟨N,hN,hn⟩ := path_equivalence hp F
  obtain ⟨C,h⟩ := exists_chart_derivative_bound_of_calabiEnergy hp e hK ht hN B
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro s hs k hk u q hq hu he z hz
  have hcomp := (hn s hs k hk u q hq hu he).2 e z (ht hz)
  have hS := hb s hs k hk u q hq hu he (e.val.symm z)
  rw [calabiFunction_apply hp hq e (ht hz)] at hS
  exact (h q hq z hz (fun v ↦ (hcomp v).1) hS).trans (le_max_left _ _)

end KAWA.Elliptic
