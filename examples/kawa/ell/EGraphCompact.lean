module

public import ECauchy
public import ETraceLift
public import ETraceCompact
public import YPrecompact

/-! # Convergence in the full parabolic graph for stationary solutions -/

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

open KAWA.Yau

/-- One subsequence converges in the norm of the full graph, including
real second derivatives on open subcharts. No derivative bound or
convergence of the multipliers is assumed. -/
theorem graph_path_compact [NeZero n] [ConnectedSpace X] (hp : IsKahler p)
    (F : FunR) (x₀ : X)
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < a) (hl : a < 1)
    (σ κ : ℕ → ℝ) (u : ℕ → FunR) (hs : ∀ i, σ i ∈ Icc (0:ℝ) 1)
    (hk : ∀ i, 0 < κ i) (hu : ∀ i, u i x₀ = 0) (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = κ i * Real.exp (σ i * F x)) :
    ∃ (φ : ℕ → ℕ) (v : ℕ → ↥D) (w : ↥D), StrictMono φ ∧
      (∀ i x (t : ↥J), (v i).val.1 (x,t) = t.val * u (φ i) x) ∧ Tendsto v atTop (𝓝 w) := by
  have : CompleteSpace ↥D :=
    potentialDomain_complete hc ha (fun i ↦ (hU i).1) (fun i ↦ (hU i).2.1)
  refine (path_subsequence hp F x₀ σ κ u hs hk hu hq he).elim fun f hf ↦
    hf.elim fun φ hφ ↦ ?_
  have h := path_trace_subsequence hp F (σ ∘ φ) (κ ∘ φ) (u ∘ φ)
    (fun i ↦ hs (φ i)) (fun i ↦ hk (φ i)) (fun i ↦ hq (φ i)) (fun i ↦ he (φ i))
  refine h.1.elim fun b hb ↦ hb.elim fun ψ hψ ↦ ?_
  let z := fun i ↦ u (φ (ψ i))
  have ht : TendstoUniformly (fun i ↦ ⇑(z i)) f atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
    exact hψ.1.tendsto_atTop.eventually (Metric.tendstoUniformly_iff.mp hφ.2.2.2 ε hε)
  have hd (j : Chart n X) (L : Set V) (hL : IsCompact L) (hL' : L ⊆ j.val.target) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ y ∈ L,
        ‖fderiv ℝ (metricTrace hp (ddC n X (z i)) ∘ j.val.symm) y‖ ≤ C := by
    obtain ⟨C,hC,H⟩ := h.2 j L hL hL'
    exact ⟨C,hC,fun i ↦ H (ψ i)⟩
  refine (trace_forcing_cauchy hp hU hK hc ha hl z (f := b) hψ.2 hd).elim fun g hg ↦ ?_
  choose v hv using fun i ↦ exists_time_mul hU hK hc ha hl (z i)
  have hv' := lift_cauchy hp hU hK hc ha hl z v g hv hg.1 ht hg.2
  exact (cauchySeq_tendsto_of_complete hv').elim fun w hw ↦
    ⟨φ ∘ ψ,v,w,hφ.2.1.comp hψ.1,hv,hw⟩

end KAWA.Elliptic
