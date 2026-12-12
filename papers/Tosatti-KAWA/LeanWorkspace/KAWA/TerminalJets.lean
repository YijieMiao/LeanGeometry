module

public import LeanWorkspace.KAWA.JetCompactness
public import LeanWorkspace.KAWA.TerminalPotential
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Smooth spatial limits of potentials at an arbitrary real time filter

The pointwise limit identifies every smooth ultrafilter limit and therefore
every spatial derivative. At the putative finite endpoint in §3, the speed
estimate supplies both the limit and the order-zero bound.
-/

public section
namespace KAWA
open Set Filter Metric
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {s : Set E}

/-- The limit is identified only on the open set. Values of chart
representatives outside their targets play no role. -/
theorem smooth_limit_of_pointwise_local_bounds (l : Filter ℝ) [l.NeBot]
    (hs : IsOpen s) (f : ℝ → E → F) (g : E → F)
    (hf : ∀ t, ∀ x ∈ s, ContDiffAt ℝ ∞ (f t) x)
    (hp : ∀ x ∈ s, Tendsto (fun t ↦ f t x) l (𝓝 (g x)))
    (hb : ∀ (m : ℕ) (K : Set E), IsCompact K → K ⊆ s →
      ∃ C : ℝ, ∀ᶠ t in l, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f t) x‖ ≤ C) :
    ContDiffOn ℝ ∞ g s ∧
      ∀ (m : ℕ) (K : Set E), IsCompact K → K ⊆ s →
        TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m (f t)) (iteratedFDeriv ℝ m g) l K := by
  have hu (u : Ultrafilter ℝ) (hl : (u : Filter ℝ) ≤ l) :
      ContDiffOn ℝ ∞ g s ∧ ∀ (m : ℕ) (K : Set E), IsCompact K → K ⊆ s →
        TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m (f t)) (iteratedFDeriv ℝ m g) u K := by
    obtain ⟨a,ha,hlim⟩ := smooth_limit_of_local_bounds u hs f hf
      (fun m K hK hKs ↦ (hb m K hK hKs).imp fun _ h ↦ h.filter_mono hl)
    have he : EqOn g a s := by
      intro x hx
      have ht := (hlim 0 {x} isCompact_singleton (singleton_subset_iff.mpr hx)).tendsto_at
        (mem_singleton x)
      exact tendsto_nhds_unique ((hp x hx).mono_left hl)
        (((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto _).comp ht)
    refine ⟨ha.congr he,?_⟩
    intro m K hK hKs
    apply (hlim m K hK hKs).congr_right
    intro x hx
    have hn : a =ᶠ[𝓝 x] g := (hs.eventually_mem (hKs hx)).mono fun _ hy ↦ he.symm hy
    exact (hn.iteratedFDeriv ℝ m).eq_of_nhds
  refine ⟨(hu _ (Ultrafilter.of_le l)).1,?_⟩
  intro m K hK hKs
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  apply Filter.mem_iff_ultrafilter.mpr
  intro u hl
  exact Metric.tendstoUniformlyOn_iff.mp ((hu u hl).2 m K hK hKs) ε hε

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- A pointwise limit of real potentials is smooth under local bounds for
each spatial derivative, with convergence on every compact coordinate set. -/
theorem smooth_potential_of_pointwise (l : Filter ℝ) [l.NeBot] (φ : ℝ → FunR) (f : X → ℝ)
    (hp : ∀ x, Tendsto (fun t ↦ φ t x) l (𝓝 (f x)))
    (hb : ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
      ∃ C : ℝ, ∀ᶠ t in l, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (φ t ∘ e.val.symm) z‖ ≤ C) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ f ∧
      ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
        TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m (φ t ∘ e.val.symm))
          (iteratedFDeriv ℝ m (f ∘ e.val.symm)) l K := by
  have h (e : Chart n X) := smooth_limit_of_pointwise_local_bounds l e.val.open_target
    (fun t ↦ φ t ∘ e.val.symm) (f ∘ e.val.symm) (fun t _ hz ↦ smooth_in_chart (φ t) e hz)
      (fun z _ ↦ hp (e.val.symm z)) (hb e)
  refine ⟨fun x ↦ ?_,fun e ↦ (h e).2⟩
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ,
    contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  let e := achart V x
  have hx : e.val x ∈ e.val.target := e.val.map_source (mem_chart_source _ _)
  exact (h e).1.contDiffAt (e.val.open_target.mem_nhds hx)

variable [T2Space X] [CompactSpace X] {w₀ : ↥(closedForms n X)}

/-- The background, volume form and error constant are chosen before the
solution. Only positive-order spatial bounds remain as input. The uniform
limit and its rate come from the flow equation and the speed estimate. -/
theorem initial_terminal_potential_smooth (h₀ : IsKahler w₀) (hpos : 0 < flowTime w₀)
    (hgap : flowTime w₀ < classTime n X w₀ (firstChernClass w₀ h₀)) :
    let T := (flowTime w₀).toReal
    ∃ (S : ℝ) (χ : ↥(closedForms n X)) (Ω : PositiveVolume n X) (A : ℝ),
      T < S ∧ (∀ t ∈ Icc 0 S, IsKahler (w₀ + t • χ)) ∧ ricciVolume Ω = -χ ∧ 0 < A ∧
      ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
        let φ := flowPotential hw.1 hw.2.2.choose Ω
        (∀ (e : Chart n X) (m : ℕ), 0 < m → ∀ K : Set V, IsCompact K → K ⊆ e.val.target →
          ∃ C : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (φ t ∘ e.val.symm) z‖ ≤ C) →
        ∃! f : FunR, TendstoUniformly (fun s ↦ ⇑(φ s)) (⇑f) (𝓝[<] T) ∧
          (∀ t ∈ Ico 0 T, ∀ x : X, |f x - φ t x| ≤ A * (T - t)) ∧
          ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
            TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m (φ t ∘ e.val.symm))
              (iteratedFDeriv ℝ m (f ∘ e.val.symm)) (𝓝[<] T) K := by
  intro T
  obtain ⟨S,χ,Ω,A,hTS,hB,hχ,hA,h⟩ := initial_terminal_potential h₀ hpos hgap
  refine ⟨S,χ,Ω,A,hTS,hB,hχ,hA,?_⟩
  intro w hw φ hb
  obtain ⟨f,⟨hf,hlim,herr⟩,_⟩ := h w hw
  have hb' (e : Chart n X) (m : ℕ) (K : Set V) (hK : IsCompact K) (hs : K ⊆ e.val.target) :
      ∃ C : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (φ t ∘ e.val.symm) z‖ ≤ C := by
    rcases m.eq_zero_or_pos with hm|hm
    · subst m
      obtain ⟨B,hbound⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
      refine ⟨B + 1,?_⟩
      filter_upwards [Metric.tendstoUniformly_iff.mp hlim 1 one_pos] with t ht z _
      rw [norm_iteratedFDeriv_zero, Function.comp_apply]
      have hd := ht (e.val.symm z)
      rw [dist_comm,dist_eq_norm] at hd
      exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans hd.le)).trans
        (add_le_add_left (hbound _ (mem_univ _)) 1)
    · exact hb e m hm K hK hs
  obtain ⟨hd,hjets⟩ := smooth_potential_of_pointwise (𝓝[<] T) φ f
    (fun x ↦ hlim.tendsto_at x) hb'
  refine ⟨⟨f,hd⟩,⟨hlim,herr,hjets⟩,?_⟩
  rintro g ⟨hg,_,_⟩
  exact ContMDiffMap.ext fun x ↦ tendsto_nhds_unique (hg.tendsto_at x) (hlim.tendsto_at x)

end KAWA
