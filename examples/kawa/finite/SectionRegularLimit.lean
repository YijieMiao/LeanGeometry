module

public import SectionLocalRegular
public import SectionLocalSingular
public import SectionPoleBarrier
public import LeanGeometry.KahlerRicciFlow.BarrierWeight

/-!
# A single smooth limit on the entire regular open set

The analytic part of KAWA Theorems 4.3–4.5. Local scalar control on a
neighborhood of each point supplies compact-uniform bounds. The resulting
limit is a single form with convergence in every order on all compacta.
-/

public section
noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ} {a : H11 n X}
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open TopologicalSpace
open scoped MatrixOrder ComplexOrder

theorem smooth_limit_iff_regular (hb : IsKahler b) (hw : IsKahlerRicciFlow b w T)
    (ht : 0 < T) (U : Opens X) [Nonempty U] :
    (∃ g : ↥(closedForms n U), OpenDomain.IsKahler g ∧ SmoothTerminalOn U w T g) ↔
      (U : Set X) ⊆ (singularitySet w T)ᶜ := by
  constructor
  · rintro ⟨g,hg,hs⟩ x hx
    exact notMem_singularitySet_of_smoothTerminalOn hw ht hg hs hx
  intro hu
  apply local_metric_limit hb hw ht U
  intro K hk hku
  have hx : ∃ B : ℝ, ∀ y ∈ K, ∀ t (h : t ∈ Ico 0 T),
      scalarCurvature (w t) (hw.2.2.choose t h) y ≤ B := by
    refine hk.induction_on ?_ ?_ ?_ ?_
    · exact ⟨0,fun _ h ↦ False.elim h⟩
    · rintro A D had ⟨B,hB⟩
      exact ⟨B,fun y hy ↦ hB y (had hy)⟩
    · rintro A D ⟨B,hB⟩ ⟨C,hC⟩
      refine ⟨max B C,?_⟩
      rintro y (hy|hy) t h
      · exact (hB y hy t h).trans (le_max_left _ _)
      · exact (hC y hy t h).trans (le_max_right _ _)
    · intro y hy
      obtain ⟨D,hd,ho,C,_,hc⟩ := scalar_bound_of_notMem_singularitySet hw (hu (hku hy))
      exact ⟨D,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hd),C,
        fun z hz t h ↦ (le_abs_self _).trans (hc t h z hz)⟩
  obtain ⟨B,hB⟩ := hx
  obtain ⟨D,hD,hd⟩ := local_metric_of_scalar_upper hb ht B
  exact ⟨D,hD,hd w hw K hB⟩

/-- Direct application to any representative of the endpoint class.
The analytic subset and the barrier do not have to be normalized. -/
theorem smooth_limit_of_poles (hb : IsKahler b) (hw : IsKahlerRicciFlow b w T)
    (ht : 0 < T) (he : classOf n X p = classOf n X b - (2 * Real.pi * T) • firstChernClass b hb)
    (ψ : X → WithBot ℝ) (hψ : UpperSemicontinuous ψ)
    (hs : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x)
    {ε : ℝ} (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → ψ (e.val.symm z) ≠ ⊥ →
      ε • metricMatrix b e z ≤ metricMatrix p e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z)) :
    singularitySet w T ⊆ {x | ψ x = ⊥} ∧
    ∀ (U : Opens X) [Nonempty U], (∀ x ∈ U, ψ x ≠ ⊥) →
      ∃ g : ↥(closedForms n U), OpenDomain.IsKahler g ∧ SmoothTerminalOn U w T g := by
  obtain ⟨χ,Ω,hΩ,hform⟩ := background_for_representative hb ht he
  rw [← hform] at hbar
  let v := singularExp ∘ ψ
  have hv : Continuous v := continuous_singularExp_of_upperSemicontinuous hψ (fun x h ↦ (hs x h).1)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  let D := max C 1
  have hd : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  let u := fun x ↦ v x / D
  have hn (x : X) : 0 ≤ u x := div_nonneg (singularExp_nonneg _) hd.le
  have hu : Continuous u := hv.div_const _
  have h1 (x : X) : u x ≤ 1 := (div_le_one hd).mpr
    ((le_abs_self _).trans ((hC x (mem_univ _)).trans (le_max_left _ _)))
  have hp (x : X) : 0 < u x ↔ ψ x ≠ ⊥ := by
    rw [show u x = v x / D from rfl,lt_div_iff₀ hd,zero_mul]
    exact singularExp_pos_iff
  have hlog (x : X) (hx : ψ x ≠ ⊥) :
      ∀ᶠ y in 𝓝 x, Real.log (u y) = (ψ y).unbotD 0 - Real.log D := by
    filter_upwards [hu.continuousAt.eventually (lt_mem_nhds ((hp x).mpr hx))] with y hy
    obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp ((hp y).mp hy)
    simp only [u,v,Function.comp_apply,← hr,singularExp_coe,WithBot.unbotD_coe]
    rw [Real.log_div (Real.exp_pos _).ne' hd.ne',Real.log_exp]
  obtain ⟨hreg,H⟩ := singular_weight_hessian ψ (Real.log D) hs hp hlog hbar
  have hl := singularitySet_subset_poles ht hb Ω hΩ hu hn h1 hreg hε H hw
  have hsub : singularitySet w T ⊆ {x | ψ x = ⊥} := by
    intro x hx
    exact Classical.byContradiction fun h ↦ ((hp x).mpr h).ne' (hl hx)
  refine ⟨hsub,?_⟩
  intro U _ hU
  exact (smooth_limit_iff_regular hb hw ht U).mpr (fun x hx h ↦ hU x hx (hsub h))

end KAWA
