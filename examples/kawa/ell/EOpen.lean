module

public import ESolve
public import EAtlas
public import EAllCharts

/-! # Nonlinear local solvability of the prescribed logarithmic volume equation -/

public section
noncomputable section
namespace KAWA.Elliptic
open Filter Set LeanGeometry
open scoped Topology Manifold ContDiff NNReal Matrix.Norms.Elementwise
set_option maxHeartbeats 4900000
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

/-- At a fixed background and atlas the same positive radius works
for every smooth datum. The test is in the full forcing norm. -/
theorem local_log_ball [NeZero n] [ConnectedSpace X] (hp : IsKahler p)
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < a) (hl : a < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : FunR) (g : ↥G), (∀ x t, g.val.1 (x,t) = f x) →
      ‖g‖ < δ → ∃ (u : X → ℝ) (c : ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) ∧
      ∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix p j z + chartLevi u j z).PosDef ∧
        Real.log ((metricMatrix p j z + chartLevi u j z).det.re /
          (metricMatrix p j z).det.re) = f (j.val.symm z) - c := by
  refine (Metric.eventually_nhds_iff.mp (solve_near hp hU hK hc ha hl)).elim fun δ hd ↦
    ⟨δ,hd.1,fun f g hg hn ↦ ?_⟩
  have hm : dist g 0 < δ := (dist_zero_right g).trans_lt hn
  refine (hd.2 (y := g) hm ⟨f,hg⟩).elim fun w hw ↦ ?_
  let u := fun x ↦ w.1.val.1 (x,τ)
  have h1 : (fun x ↦ potentialValue w.1 (x,1)) = u := by
    funext x
    unfold potentialValue
    dsimp only
    rw [projIcc_of_mem _ (right_mem_Icc.mpr zero_le_one)]
  have hs : ∀ j : Chart n X, ∀ z ∈ j.val.target,
      ContDiffAt ℝ 2 (u ∘ j.val.symm) z := by
    rw [← h1]
    exact potentialValue_contDiffAt hc (fun i ↦ (hU i).1) (fun i ↦ (hU i).2.1)
      w.1 1 (right_mem_Icc.mpr zero_le_one)
  refine ⟨u,w.2,hs,positive_slices_global hp hK hc u (fun x ↦ f x - w.2) hs ?_⟩
  intro i z hz
  have h := hw.2 i z hz
  exact ⟨h.1,h.2.trans (congrArg (· - w.2) (hg _ τ))⟩

/-- Near any smooth Kähler metric the normalized logarithmic equation
has genuine positive C² solutions along any smooth direction, on both
sides of zero. The potential is common to all holomorphic charts. -/
theorem local_log_solution [NeZero n] [ConnectedSpace X] (hp : IsKahler p) (f : FunR) :
    ∀ᶠ r : ℝ in 𝓝 0, ∃ (u : X → ℝ) (c : ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) ∧
      ∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix p j z + chartLevi u j z).PosDef ∧
        Real.log ((metricMatrix p j z + chartLevi u j z).det.re /
          (metricMatrix p j z).det.re) = r * f (j.val.symm z) - c := by
  refine (atlas_forcing n X).elim fun s h ↦ h.elim fun e h ↦ h.elim fun K h ↦
    h.elim fun U hu ↦ ?_
  have ha : 0 < (1/2:ℝ) := by norm_num
  have hl : (1/2:ℝ) < 1 := by norm_num
  refine (hu.2.2.2 _ ha hl f).elim fun g hg ↦ ?_
  refine (local_log_ball hp hu.1 hu.2.1 hu.2.2.1 ha hl).elim fun δ hδ ↦ ?_
  have ht : Tendsto (fun r : ℝ ↦ ‖r • g‖) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun r : ℝ ↦ ‖r • g‖) :=
      (continuous_id.smul continuous_const).norm
    have hh := h.tendsto (0:ℝ)
    simpa only [zero_smul,norm_zero] using hh
  filter_upwards [ht.eventually (gt_mem_nhds hδ.1)] with r hr
  exact hδ.2 (r • f) (r • g) (fun x t ↦ congrArg (r * ·) (hg x t)) hr

end KAWA.Elliptic
