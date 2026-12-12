module

public import LeanWorkspace.KAWA.JetCompactness
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Compactness of sequences of smooth closed (1,1)-forms

A finite cover of the manifold suffices for extracting a subsequence
at derivative order zero. Uniqueness of the pointwise limit identifies
the limit of every higher jet on all compact coordinate sets.
-/

public section
namespace KAWA
open Set Filter Metric
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "Alt" => (V [⋀^Fin 2]→L[ℝ] ℝ)

private theorem closedForm_coordChange (a : ↥(closedForms n X)) (e f : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) :
    a.val e z = ContinuousAlternatingMap.compContinuousLinearMapCLM
      ((fderiv ℂ (f.val ∘ e.val.symm) z).restrictScalars ℝ)
      (a.val f (f.val (e.val.symm z))) := by
  apply ContinuousAlternatingMap.ext
  intro p
  have he : p = ![p 0,p 1] := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [he]
  rw [a.property.2.2 e f z hz hx]
  change _ = a.val f (f.val (e.val.symm z)) ((fderiv ℂ (f.val ∘ e.val.symm) z) ∘ p)
  congr 1
  funext i
  fin_cases i <;> rfl

variable [CompactSpace X]

/-- The zero-th order convergence on finitely many compact chart pieces
already suffices to obtain a single pointwise convergent time sequence. -/
theorem exists_pointwise_sequence_of_chart_limit (w : ℝ → ↥(closedForms n X))
    (b : ↥(closedForms n X)) (u : Ultrafilter ℝ) (hu : (u : Filter ℝ) ≤ atTop)
    (h : ∀ (e : Chart n X) (K : Set V), IsCompact K → K ⊆ e.val.target →
      TendstoUniformlyOn (fun t ↦ (w t).val e) (b.val e) u K) :
    ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        Tendsto (fun k ↦ (w (τ k)).val e z) atTop (𝓝 (b.val e z)) := by
  let c (x : X) := chartAt V x x
  have hc (x : X) : c x ∈ (chartAt V x).target := (chartAt V x).map_source (mem_chart_source V x)
  choose r hr hs using fun x ↦ nhds_basis_closedBall.mem_iff.mp
    ((chartAt V x).open_target.mem_nhds (hc x))
  let U (x : X) := (chartAt V x).source ∩ (chartAt V x) ⁻¹' ball (c x) (r x)
  have ho (x : X) : IsOpen (U x) := (chartAt V x).isOpen_inter_preimage isOpen_ball
  have hcov : univ ⊆ ⋃ x, U x := fun x _ ↦
    mem_iUnion.mpr ⟨x,mem_chart_source V x,mem_ball_self (hr x)⟩
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover U ho hcov
  let δ (k : ℕ) := ((k : ℝ)+1)⁻¹
  have hδ (k : ℕ) : 0 < δ k := inv_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
  have hd : Tendsto δ atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hT (k : ℕ) : ∃ t : ℝ, (k : ℝ) ≤ t ∧ ∀ x ∈ I, ∀ y ∈ closedBall (c x) (r x),
      dist (b.val (achart V x) y) ((w t).val (achart V x) y) < δ k := by
    apply Eventually.exists (f := (u : Filter ℝ))
    apply Eventually.and ((eventually_ge_atTop (k : ℝ)).filter_mono hu)
    rw [eventually_all_finset]
    intro x _
    exact Metric.tendstoUniformlyOn_iff.mp
      (h (achart V x) _ (isCompact_closedBall (c x) (r x)) (hs x)) _ (hδ k)
  choose τ ht hτ using hT
  refine ⟨τ,tendsto_atTop_mono ht tendsto_natCast_atTop_atTop,?_⟩
  intro e z hz
  obtain ⟨x,hx,hmem⟩ := mem_iUnion₂.mp (hI (mem_univ (e.val.symm z)))
  let f := achart V x
  have hpt : Tendsto (fun k ↦ (w (τ k)).val f (f.val (e.val.symm z))) atTop
      (𝓝 (b.val f (f.val (e.val.symm z)))) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [hd.eventually (gt_mem_nhds hε)] with k hk
    rw [dist_comm]
    exact (hτ k x hx _ (ball_subset_closedBall hmem.2)).trans hk
  simp_rw [closedForm_coordChange _ e f hz hmem.1]
  exact ((ContinuousAlternatingMap.compContinuousLinearMapCLM
    ((fderiv ℂ (f.val ∘ e.val.symm) z).restrictScalars ℝ)).continuous.tendsto _).comp hpt

omit [CompactSpace X] in
private theorem closedForms_smooth_limit_of_pointwise (w : ℝ → ↥(closedForms n X))
    (b : ↥(closedForms n X))
    (hb : ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
      ∃ C : ℝ, ∀ᶠ t in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ m ((w t).val e) z‖ ≤ C)
    (hp : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Tendsto (fun t ↦ (w t).val e z) atTop (𝓝 (b.val e z))) :
    ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
      TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m ((w t).val e))
        (iteratedFDeriv ℝ m (b.val e)) atTop K := by
  intro e m K hK hs
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  apply Filter.mem_iff_ultrafilter.mpr
  intro u hu
  obtain ⟨a,ha⟩ := closedForms_limit_of_local_bounds u w
    (fun e k L hL hLs ↦ (hb e k L hL hLs).imp fun _ h ↦ h.filter_mono hu)
  have he : a = b := by
    apply Subtype.ext
    funext f z
    by_cases hz : z ∈ f.val.target
    · have h := (ha f 0 {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at
        (mem_singleton z)
      exact tendsto_nhds_unique
        (((continuousMultilinearCurryFin0 ℝ V Alt).continuous.tendsto _).comp h)
        ((hp f z hz).mono_left hu)
    · rw [a.property.1 f z hz,b.property.1 f z hz]
  subst a
  exact Metric.tendstoUniformlyOn_iff.mp (ha e m K hK hs) ε hε

/-- Smooth subsequence compactness for arbitrary sequences of closed real
(1,1)-forms on X. The estimates are allowed to hold only eventually, with
independent constants at every derivative order and on every compact subset. -/
theorem closedForms_smooth_subsequence (w : ℕ → ↥(closedForms n X))
    (hb : ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
      ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ m ((w k).val e) z‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (b : ↥(closedForms n X)), StrictMono σ ∧
      ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
        TendstoUniformlyOn (fun k ↦ iteratedFDeriv ℝ m ((w (σ k)).val e))
          (iteratedFDeriv ℝ m (b.val e)) atTop K := by
  let v (t : ℝ) := w ⌊t⌋₊
  let u := Ultrafilter.of (atTop : Filter ℝ)
  have hu : (u : Filter ℝ) ≤ atTop := Ultrafilter.of_le _
  have hfloor : Tendsto (fun t : ℝ ↦ ⌊t⌋₊) atTop atTop := tendsto_nat_floor_atTop
  obtain ⟨b,hb'⟩ := closedForms_limit_of_local_bounds u v
    (fun e m K hK hs ↦ (hb e m K hK hs).imp fun _ h ↦ (hfloor.eventually h).filter_mono hu)
  have h₀ (e : Chart n X) (K : Set V) (hK : IsCompact K) (hs : K ⊆ e.val.target) :
      TendstoUniformlyOn (fun t ↦ (v t).val e) (b.val e) u K :=
    (continuousMultilinearCurryFin0 ℝ V Alt).isometry.uniformContinuous.comp_tendstoUniformlyOn
      (hb' e 0 K hK hs)
  obtain ⟨τ,ht,hpt⟩ := exists_pointwise_sequence_of_chart_limit v b u hu h₀
  obtain ⟨ψ,hψ,hσ⟩ := strictMono_subseq_of_tendsto_atTop (hfloor.comp ht)
  let σ (k : ℕ) := ⌊τ (ψ k)⌋₊
  let a (t : ℝ) := w (σ ⌊t⌋₊)
  have hlim := closedForms_smooth_limit_of_pointwise a b
    (fun e m K hK hs ↦ (hb e m K hK hs).imp fun _ h ↦
      (hσ.tendsto_atTop.comp hfloor).eventually h)
    (fun e z hz ↦ (hpt e z hz).comp (hψ.tendsto_atTop.comp hfloor))
  refine ⟨σ,b,hσ,?_⟩
  intro e m K hK hs
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Metric.tendstoUniformlyOn_iff.mp (hlim e m K hK hs) ε hε)
  simpa only [a,Nat.floor_natCast] using h

end KAWA
