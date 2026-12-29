module

public import ELimit
public import EHolder

/-! # Second derivatives and positivity at an arbitrary limiting parameter -/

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

/-- A normalized sequence of smooth solutions with converging parameters
has a positive C² solution with locally Hölder real Hessian at the limit. No spatial estimates, potential
limit, or limit of the multiplicative constants are required as input. -/
theorem path_subsequence_holder (hp : IsKahler p) (F : FunR) (x₀ : X)
    (σ κ : ℕ → ℝ) (u : ℕ → FunR) (hs : ∀ i, σ i ∈ Icc (0:ℝ) 1)
    (hk : ∀ i, 0 < κ i) (hu : ∀ i, u i x₀ = 0) (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = κ i * Real.exp (σ i * F x))
    {r : ℝ} (hr : Tendsto σ atTop (𝓝 r)) :
    ∃ (f : X → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ x, Tendsto (fun i ↦ u (φ i) x) atTop (𝓝 (f x))) ∧ f x₀ = 0 ∧
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (f ∘ j.val.symm) z) ∧
      LocallyHolderHessian n (1/2) f ∧
      ∃ b : ℝ, 0 < b ∧ ∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix p j z + chartLevi f j z).PosDef ∧
        Real.log ((metricMatrix p j z + chartLevi f j z).det.re /
          (metricMatrix p j z).det.re) = r * F (j.val.symm z) - (-Real.log b) := by
  refine (atlas_forcing n X).elim fun s h ↦ h.elim fun e h ↦ h.elim fun K h ↦
    h.elim fun U h ↦ ?_
  have hU := h.1
  have hK := h.2.1
  have hc := h.2.2.1
  let A : ℝ≥0 := 1/2
  have ha : 0 < (A:ℝ) := by norm_num [A]
  have hl : (A:ℝ) < 1 := by norm_num [A]
  refine (graph_path_compact hp F x₀ hU hK hc ha hl σ κ u hs hk hu hq he).elim
    fun φ h ↦ h.elim fun v h ↦ h.elim fun w hw ↦ ?_
  let f := fun x ↦ w.val.1 (x,τ)
  have hlim := graph_path_limit hp F hU hK hc ha (u ∘ φ) v hw.2.1 w hw.2.2
    (σ ∘ φ) (κ ∘ φ) (fun i ↦ hs (φ i)) (fun i ↦ hk (φ i)) (fun i ↦ hq (φ i))
    (fun i ↦ he (φ i)) (hr.comp hw.1.tendsto_atTop)
  have h0 : f x₀ = 0 := tendsto_nhds_unique (hlim.1 x₀)
    (tendsto_const_nhds.congr fun i ↦ (hu (φ i)).symm)
  refine ⟨f,φ,hw.1,hlim.1,h0,hlim.2.1,terminal_hessian A (by norm_num [A]) (by norm_num [A])
    (fun i ↦ (hU i).1) (fun i ↦ (hU i).2.1) hK hc w,?_⟩
  exact hlim.2.2.elim fun b hb ↦ ⟨b,hb.1,hb.2.2⟩

/-- Every pointwise limit of normalized smooth solutions is locally C² with Hölder Hessian and
satisfies the limiting equation in every chart. The proof does not
differentiate a pointwise limit or assume convergence of its derivatives. -/
theorem path_limit_holder (hp : IsKahler p) (F : FunR) (x₀ : X)
    (σ κ : ℕ → ℝ) (u : ℕ → FunR) (hs : ∀ i, σ i ∈ Icc (0:ℝ) 1)
    (hk : ∀ i, 0 < κ i) (hu : ∀ i, u i x₀ = 0) (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = κ i * Real.exp (σ i * F x))
    {r : ℝ} (hr : Tendsto σ atTop (𝓝 r))
    {f : X → ℝ} (ht : ∀ x, Tendsto (fun i ↦ u i x) atTop (𝓝 (f x))) :
    (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (f ∘ j.val.symm) z) ∧
      LocallyHolderHessian n (1/2) f ∧
      ∃ b : ℝ, 0 < b ∧ ∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix p j z + chartLevi f j z).PosDef ∧
        Real.log ((metricMatrix p j z + chartLevi f j z).det.re /
          (metricMatrix p j z).det.re) = r * F (j.val.symm z) - (-Real.log b) := by
  obtain ⟨g,φ,hφ,hg,_,h⟩ := path_subsequence_holder hp F x₀ σ κ u hs hk hu hq he hr
  have heq : f = g := funext fun x ↦
    tendsto_nhds_unique ((ht x).comp hφ.tendsto_atTop) (hg x)
  rwa [heq]

end KAWA.Elliptic
