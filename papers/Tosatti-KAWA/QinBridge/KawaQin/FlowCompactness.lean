module

public import LeanWorkspace.KAWA.ClosedFormCompactness
public import KawaQin.TensorLimit
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# From the local higher-order estimates to the convergence in KAWA Theorem 5.2

We first recover a pointwise convergent time sequence from a simultaneous
local smooth ultrafilter limit. This uses compactness of X only for a finite
chart cover at order zero. The Einstein equation identifies every such limit.
-/

public section
namespace KAWA
open Set Filter Metric
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "Alt" => (V [⋀^Fin 2]→L[ℝ] ℝ)

/-- Smooth convergence implies local bounds of every finite order, with the
starting time and the constant both allowed to depend on the compact set. -/
theorem SmoothLimitOn.local_bounds {U : TopologicalSpace.Opens X}
    {w : ℝ → ↥(closedForms n X)} {L : RawForm n X} (h : SmoothLimitOn U w L)
    (e : Chart n X) (m : ℕ) (K : Set V) (hK : IsCompact K)
    (hs : K ⊆ e.val.target ∩ e.val.symm ⁻¹' (U : Set X)) :
    ∃ C : ℝ, ∀ᶠ t in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ m ((w t).val e) z‖ ≤ C := by
  have hc : ContinuousOn (iteratedFDeriv ℝ m (L e)) K := fun z hz ↦
    (((h e).1 z (hs hz)).continuousAt_iteratedFDeriv (k := m) (by simp)).continuousWithinAt
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn hc
  have ht := (h e).2 m K hK hs
  refine ⟨A+1,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 one_pos] with t h' z hz
  have hd := h' z hz
  rw [dist_comm,dist_eq_norm] at hd
  exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans hd.le)).trans
    (add_le_add_left (hA z hz) 1)

variable [CompactSpace X]
variable [T2Space X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}

/-- Every local derivative bound can have its own constant and starting time.
No convergence, precompactness or candidate limit is assumed. -/
theorem negative_normalized_smooth_limit_of_bounds (h₀ : IsKahler w₀)
    (hneg : -firstChernClass w₀ h₀ ∈ kahlerCone n X) (hw : IsNormalizedFlow w₀ w)
    (hb : ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
      ∃ C : ℝ, ∀ᶠ t in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ m ((w t).val e) z‖ ≤ C) :
    ∃ (b : ↥(closedForms n X)) (hp : IsKahler b), ricciForm b hp = -b ∧
      SmoothLimitOn ⊤ w b.val ∧
      ∀ (a : ↥(closedForms n X)) (ha : IsKahler a), ricciForm a ha = -a → a = b := by
  have hlim (u : Ultrafilter ℝ) (hu : (u : Filter ℝ) ≤ atTop) :
      ∃ (b : ↥(closedForms n X)) (hp : IsKahler b), ricciForm b hp = -b ∧
      ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
        TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m ((w t).val e))
          (iteratedFDeriv ℝ m (b.val e)) u K := by
    obtain ⟨b,hb'⟩ := closedForms_limit_of_local_bounds u w
      (fun e m K hK hs ↦ (hb e m K hK hs).imp fun _ h ↦ h.filter_mono hu)
    have h₀' (e : Chart n X) (K : Set V) (hK : IsCompact K) (hs : K ⊆ e.val.target) :
        TendstoUniformlyOn (fun t ↦ (w t).val e) (b.val e) u K :=
      (continuousMultilinearCurryFin0 ℝ V Alt).isometry.uniformContinuous.comp_tendstoUniformlyOn
        (hb' e 0 K hK hs)
    obtain ⟨τ,ht,hpt⟩ := exists_pointwise_sequence_of_chart_limit w b u hu h₀'
    obtain ⟨hp,he⟩ := negative_normalized_tensor_cluster h₀ hneg hw ht hpt
    exact ⟨b,hp,he,hb'⟩
  obtain ⟨b,hp,he,_⟩ := hlim _ (Ultrafilter.of_le atTop)
  refine ⟨b,hp,he,?_,fun a ha h ↦ negative_einstein_unique ha hp h he⟩
  intro e
  refine ⟨fun z hz ↦ (b.property.2.1 e z hz.1).1,?_⟩
  intro m K hK hsub
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  apply Filter.mem_iff_ultrafilter.mpr
  intro u hu
  obtain ⟨c,hc,hEc,hconv⟩ := hlim u hu
  have hh := negative_einstein_unique hc hp hEc he
  subst c
  exact Metric.tendstoUniformlyOn_iff.mp (hconv e m K hK (fun z hz ↦ (hsub hz).1)) ε hε

/-- For a given long-time flow, the full convergence and uniqueness conclusion
of Theorem 5.2 is equivalent to local bounds for the normalized spatial jets. -/
theorem negative_rescaled_convergence_iff_bounds (h₀ : IsKahler w₀)
    (hneg : -firstChernClass w₀ h₀ ∈ kahlerCone n X) (hw : IsKahlerRicciFlowOn w₀ w ⊤) :
    (∃ (b : ↥(closedForms n X)) (hp : IsKahler b), ricciForm b hp = -b ∧
      SmoothLimitOn ⊤ (fun s ↦ (1 / s) • w s) b.val ∧
      ∀ (a : ↥(closedForms n X)) (ha : IsKahler a), ricciForm a ha = -a → a = b) ↔
    ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
      ∃ C : ℝ, ∀ᶠ t in atTop, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ m ((normalizeFlow w t).val e) z‖ ≤ C := by
  constructor
  · rintro ⟨b,_,_,hlim,_⟩ e m K hK hsub
    have hn : SmoothLimitOn ⊤ (normalizeFlow w) b.val := (rescaled_limit_iff ⊤ w _).mp hlim
    exact hn.local_bounds e m K hK (fun z hz ↦ ⟨hsub hz,mem_univ _⟩)
  · intro h
    obtain ⟨b,hp,he,hlim,hu⟩ := negative_normalized_smooth_limit_of_bounds h₀ hneg
      (normalize_isFlow hw) h
    exact ⟨b,hp,he,(rescaled_limit_iff ⊤ w _).mpr hlim,hu⟩

/-- The same criterion applies directly to the original rescaling in the
lecture notes. Every divergent time sequence has a C∞-convergent subsequence
by compactness of closed forms. Its limit is necessarily Kähler–Einstein. -/
theorem negative_rescaled_convergence_iff_rescaled_bounds (h₀ : IsKahler w₀)
    (hneg : -firstChernClass w₀ h₀ ∈ kahlerCone n X) (hw : IsKahlerRicciFlowOn w₀ w ⊤) :
    (∃ (b : ↥(closedForms n X)) (hp : IsKahler b), ricciForm b hp = -b ∧
      SmoothLimitOn ⊤ (fun s ↦ (1 / s) • w s) b.val ∧
      ∀ (a : ↥(closedForms n X)) (ha : IsKahler a), ricciForm a ha = -a → a = b) ↔
    ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
      ∃ C : ℝ, ∀ᶠ t in atTop, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ m (((1 / t) • w t).val e) z‖ ≤ C := by
  constructor
  · rintro ⟨b,_,_,hlim,_⟩ e m K hK hs
    exact hlim.local_bounds e m K hK (fun z hz ↦ ⟨hs hz,mem_univ _⟩)
  · intro hb
    apply negative_rescaled_convergence_of_subsequences h₀ hneg hw
    intro τ ht
    exact closedForms_smooth_subsequence (fun k ↦ (1 / τ k) • w (τ k))
      (fun e m K hK hs ↦ (hb e m K hK hs).imp fun _ h ↦ ht.eventually h)

end KAWA
