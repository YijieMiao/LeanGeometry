module

public import EContinueStep
public import EHolderOpen
public import EHolderLimit

/-!
# Continuation along the Calabi path with Hölder Hessian control

Graph compactness and the Calabi estimate give the C² closedness step.
The remaining regularity assumption concerns single solutions only.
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

/-- Closedness requires only smoothness of individual positive locally C² Hölder-Hessian
solutions. No uniform higher derivatives or C² convergence are assumed. -/
theorem isClosed_path_of_holder_regular (hp : IsKahler p) (F : FunR) (x₀ : X)
    (hreg : ∀ (q : ↥(closedForms n X)) (_ : IsKahler q) (r c : ℝ) (u : X → ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) →
      LocallyHolderHessian n (1/2) u →
      (∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix q j z + chartLevi u j z).PosDef ∧
        Real.log ((metricMatrix q j z + chartLevi u j z).det.re /
          (metricMatrix q j z).det.re) = r * F (j.val.symm z) - c) →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ u) :
    IsClosed {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ ∃ (k : ℝ) (u : FunR), 0 < k ∧ u x₀ = 0 ∧
      IsKahler (p + ddC n X u) ∧
      ∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (s * F x)} := by
  apply isSeqClosed_iff_isClosed.mp
  intro s r h hr
  have hs (j : ℕ) : s j ∈ Icc (0 : ℝ) 1 := (h j).1
  refine ⟨isClosed_Icc.mem_of_tendsto hr (Eventually.of_forall hs),?_⟩
  choose k u hk hu hq he using fun j ↦ (h j).2
  obtain ⟨f,_,_,_,_,hf,hH,b,hb,hlog⟩ := path_subsequence_holder hp F x₀ s k u hs hk hu hq he hr
  let v : FunR := ⟨f,hreg p hp r (-Real.log b) f hf hH hlog⟩
  have hzero : IsKahler (p + ddC n X (0 : FunR)) := by rwa [map_zero,add_zero]
  have hbase (x : X) : relativeDet hp (p + ddC n X (0 : FunR)) x =
      1 * Real.exp (0 * F x) := by
    rw [map_zero,add_zero,self_density,zero_mul,Real.exp_zero,one_mul]
  have hstep := add_log_correction hp F x₀ 0 hzero hbase r (-Real.log b) v
    (by rw [map_zero,add_zero]; exact hlog)
  rw [neg_neg,Real.exp_log hb,one_mul,zero_add] at hstep
  obtain ⟨w,hw,hq',he'⟩ := hstep
  exact ⟨b,w,hb,hw,hq',he'⟩

/-- The smooth continuity path, conditional solely on the regularity
of individual locally C² Hölder-Hessian solutions with smooth logarithmic right hand side. -/
theorem path_exists_of_holder_regular (hp : IsKahler p) (F : FunR) (x₀ : X)
    (hreg : ∀ (q : ↥(closedForms n X)) (_ : IsKahler q) (r c : ℝ) (u : X → ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) →
      LocallyHolderHessian n (1/2) u →
      (∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix q j z + chartLevi u j z).PosDef ∧
        Real.log ((metricMatrix q j z + chartLevi u j z).det.re /
          (metricMatrix q j z).det.re) = r * F (j.val.symm z) - c) →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ u) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∃ (k : ℝ) (u : FunR), 0 < k ∧ u x₀ = 0 ∧
      IsKahler (p + ddC n X u) ∧
      ∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (s * F x) := by
  refine forall_Icc_of_closed_of_eventually _ ?_
    (isClosed_path_of_holder_regular hp F x₀ hreg) ?_
  · refine ⟨1,0,zero_lt_one,rfl,?_,?_⟩
    · rwa [map_zero,add_zero]
    intro x
    rw [map_zero,add_zero,self_density,zero_mul,Real.exp_zero,one_mul]
  rintro s _ ⟨k,u,hk,_,hq,he⟩
  filter_upwards [local_log_holder hq F] with r h
  obtain ⟨v,c,hv,hH,hlog⟩ := h
  let g : FunR := ⟨v,hreg _ hq r c v hv hH hlog⟩
  obtain ⟨w,hw,hp',he'⟩ := add_log_correction hp F x₀ u hq he r c g hlog
  exact ⟨k * Real.exp (-c),w,mul_pos hk (Real.exp_pos _),hw,hp',he'⟩

end KAWA.Elliptic
