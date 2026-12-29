module

public import LeanGeometry.KahlerRicciFlow.TerminalJets
public import YStability
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Local spatial bounds and closedness of the Calabi path

The smooth limit argument of KAWA v5 §3.4 is adapted to each open
coordinate neighborhood. Uniform convergence supplies the zeroth-order
bound. For the Calabi path, uniform convergence itself follows along a
subsequence from the oscillation and trace estimates.
-/

public section
noncomputable section
namespace KAWA.Elliptic
open KAWA.Yau Set Filter
open scoped Topology Manifold ContDiff
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- Uniform convergence and local bounds on all positive spatial
derivatives suffice for smoothness of the limit in the real model. -/
theorem contMDiff_of_uniform_limit (u : ℕ → FunR) (f : X → ℝ)
    (ht : TendstoUniformly (fun j ↦ ⇑(u j)) f atTop)
    (hb : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ∃ W : Set V, IsOpen W ∧ z ∈ W ∧ W ⊆ e.val.target ∧
        ∀ m : ℕ, 0 < m → ∃ C : ℝ, ∀ j, ∀ y ∈ W,
          ‖iteratedFDeriv ℝ m (u j ∘ e.val.symm) y‖ ≤ C) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ f := by
  have hf : Continuous f := ht.continuous
    (Eventually.of_forall fun j ↦ (u j).contMDiff.continuous).frequently
  have hfloor : Tendsto (fun t : ℝ ↦ ⌊t⌋₊) atTop atTop := tendsto_nat_floor_atTop
  intro x
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ,
    contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  let e := achart V x
  have hx : e.val x ∈ e.val.target := e.val.map_source (mem_chart_source _ _)
  obtain ⟨W,ho,hw,he,h⟩ := hb e _ hx
  have hbound (m : ℕ) (K : Set V) (hk : IsCompact K) (hs : K ⊆ W) :
      ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ m (u ⌊t⌋₊ ∘ e.val.symm) z‖ ≤ C := by
    rcases m.eq_zero_or_pos with hm | hm
    · subst m
      have hc : ContinuousOn (f ∘ e.val.symm) K :=
        hf.comp_continuousOn (e.val.continuousOn_symm.mono (hs.trans he))
      obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hc
      refine ⟨B + 1,?_⟩
      filter_upwards [hfloor.eventually (Metric.tendstoUniformly_iff.mp ht 1 one_pos)]
        with t ht' z hz
      rw [norm_iteratedFDeriv_zero, Function.comp_apply]
      have hd := ht' (e.val.symm z)
      rw [dist_comm, dist_eq_norm] at hd
      exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans hd.le)).trans
        (add_le_add_left (hB z hz) 1)
    obtain ⟨C,hC⟩ := h m hm
    exact ⟨C,Eventually.of_forall fun t z hz ↦ hC ⌊t⌋₊ z (hs hz)⟩
  have hsmooth := smooth_limit_of_pointwise_local_bounds (atTop : Filter ℝ) ho
    (fun t : ℝ ↦ u ⌊t⌋₊ ∘ e.val.symm) (f ∘ e.val.symm)
    (fun t _ hz ↦ smooth_in_chart (u ⌊t⌋₊) e (he hz))
    (fun z _ ↦ (ht.tendsto_at (e.val.symm z)).comp hfloor) hbound
  exact hsmooth.1.contDiffAt (ho.mem_nhds hw)

variable [T2Space X] [CompactSpace X] [NeZero n] [ConnectedSpace X]
    {p : ↥(closedForms n X)}

/-- Closedness among all real parameters of the normalized solvability
set in the unit interval, conditional only on uniform local bounds for
the positive spatial derivatives of its smooth solutions. -/
theorem isClosed_path_of_local_bounds (hp : IsKahler p) (F : FunR) (x₀ : X)
    (hb : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ∃ W : Set V, IsOpen W ∧ z ∈ W ∧ W ⊆ e.val.target ∧
        ∀ m : ℕ, 0 < m → ∃ C : ℝ,
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ (k : ℝ) (u : FunR), 0 < k → u x₀ = 0 →
            IsKahler (p + ddC n X u) →
            (∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (s * F x)) →
            ∀ y ∈ W, ‖iteratedFDeriv ℝ m (u ∘ e.val.symm) y‖ ≤ C) :
    IsClosed {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ ∃ (k : ℝ) (u : FunR), 0 < k ∧ u x₀ = 0 ∧
      IsKahler (p + ddC n X u) ∧
      ∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (s * F x)} := by
  apply isSeqClosed_iff_isClosed.mp
  intro s r h hr
  have hs (j : ℕ) : s j ∈ Icc (0 : ℝ) 1 := (h j).1
  refine ⟨isClosed_Icc.mem_of_tendsto hr (Eventually.of_forall hs),?_⟩
  choose k u hk hu hq he using fun j ↦ (h j).2
  obtain ⟨f,φ,_,hφ,hf,ht⟩ := path_subsequence hp F x₀ s k u hs hk hu hq he
  have hd : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ f := by
    apply contMDiff_of_uniform_limit (fun j ↦ u (φ j)) f ht
    intro e z hz
    obtain ⟨W,ho,hw,hW,hb'⟩ := hb e z hz
    refine ⟨W,ho,hw,hW,fun m hm ↦ ?_⟩
    obtain ⟨C,hC⟩ := hb' m hm
    exact ⟨C,fun j ↦ hC _ (hs (φ j)) _ _ (hk (φ j)) (hu (φ j)) (hq (φ j)) (he (φ j))⟩
  let g : FunR := ⟨f,hd⟩
  obtain ⟨b,hb',_,hg,he'⟩ := path_smooth_limit hp F (s ∘ φ) (k ∘ φ) (u ∘ φ)
    (fun j ↦ hs (φ j)) (fun j ↦ hk (φ j)) (fun j ↦ hq (φ j)) (fun j ↦ he (φ j))
    (hr.comp hφ.tendsto_atTop) g ht
  exact ⟨b,g,hb',hf,hg,he'⟩

end KAWA.Elliptic
