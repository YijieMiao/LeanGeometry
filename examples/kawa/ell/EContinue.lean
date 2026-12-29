module

public import EContinueStep
public import EOpen

/-!
# Continuation along the normalized Calabi path

Small changes in the parameter use the local logarithmic equation at
the current metric. Smooth regularity of positive C² solutions supplies
openness in the smooth class. Positive-order estimates uniform in the
parameter supply closedness.
-/

public section
noncomputable section
namespace KAWA.Elliptic
open KAWA.Yau Set Filter
open scoped Topology Manifold ContDiff ComplexOrder
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] [NeZero n] [ConnectedSpace X]
  {p : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- Normalized smooth solutions exist at every parameter assuming local
uniform positive-order estimates along the path and smooth regularity
for the positive C² logarithmic equation. -/
theorem path_exists_of_local_bounds (hp : IsKahler p) (F : FunR) (x₀ : X)
    (hb : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ∃ W : Set V, IsOpen W ∧ z ∈ W ∧ W ⊆ e.val.target ∧
        ∀ m : ℕ, 0 < m → ∃ C : ℝ,
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ (k : ℝ) (u : FunR), 0 < k → u x₀ = 0 →
            IsKahler (p + ddC n X u) →
            (∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (s * F x)) →
            ∀ y ∈ W, ‖iteratedFDeriv ℝ m (u ∘ e.val.symm) y‖ ≤ C)
    (hreg : ∀ (q : ↥(closedForms n X)) (_ : IsKahler q) (r c : ℝ) (u : X → ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) →
      (∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix q j z + chartLevi u j z).PosDef ∧
        Real.log ((metricMatrix q j z + chartLevi u j z).det.re /
          (metricMatrix q j z).det.re) = r * F (j.val.symm z) - c) →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ u) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∃ (k : ℝ) (u : FunR), 0 < k ∧ u x₀ = 0 ∧
      IsKahler (p + ddC n X u) ∧
      ∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (s * F x) := by
  refine forall_Icc_of_closed_of_eventually _ ?_
    (isClosed_path_of_local_bounds hp F x₀ hb) ?_
  · refine ⟨1,0,zero_lt_one,rfl,?_,?_⟩
    · rwa [map_zero,add_zero]
    intro x
    rw [map_zero,add_zero,self_density,zero_mul,Real.exp_zero,one_mul]
  rintro s _ ⟨k,u,hk,_,hq,he⟩
  filter_upwards [local_log_solution hq F] with r h
  obtain ⟨v,c,hv,hlog⟩ := h
  let g : FunR := ⟨v,hreg _ hq r c v hv hlog⟩
  obtain ⟨w,hw,hp',he'⟩ := add_log_correction hp F x₀ u hq he r c g hlog
  exact ⟨k * Real.exp (-c),w,mul_pos hk (Real.exp_pos _),hw,hp',he'⟩

end KAWA.Elliptic
