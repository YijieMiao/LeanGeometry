module

public import CTGlobalIntegrability
public import CTNormalAnalytic
public import CTNormalUpper
public import CTLogSmooth
public import CTRichberg

/-! # Classical limits of the upper-test argument and the KAWA barrier conclusions

These results start from specified logarithmic models. No existence of
a model in a nef class, or identification of its polar set, is assumed
as a consequence of nefness here.
-/

public section
noncomputable section
namespace KAWA.CT
open Set Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ} {a : H11 n X}
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open scoped MatrixOrder ComplexOrder
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

open MeasureTheory
variable {u : X → WithBot ℝ} {c : ℝ}

/-- For genuine logarithmic models the upper-test and classical off-pole
bounds are equivalent. The distributional comparison is a separate problem. -/
theorem upperLevi_iff (hm : ∀ x, LogModelAt n u x) :
    (∀ x, UpperLeviAt b p c u x) ↔
    ∀ (e : Chart n X) z, z ∈ e.val.target → u (e.val.symm z) ≠ ⊥ →
      c • metricMatrix b e z ≤ metricMatrix p e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (u y).unbotD 0) ∘ e.val.symm)) z) := by
  refine ⟨fun h e z hz hx ↦ (h _).classical_bound hm hx e z hz rfl,?_⟩
  intro h x
  let e := achart (Fin n → ℂ) x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  apply UpperLeviAt.of_regular_chart e hx
  intro hf
  let F := fun y ↦ (u y).unbotD 0
  have hs := contMDiffAt_iff_source.mp (((hm x).smooth hf).of_le (m := 2) (by simp))
  rw [ModelWithCorners.range_eq_univ,contMDiffWithinAt_univ,contMDiffAt_iff_contDiffAt] at hs
  refine ⟨F ∘ e.val.symm,hs,?_,h e _ (e.val.map_source hx) (by rwa [e.val.left_inv hx])⟩
  have ht := (e.val.continuousAt_symm (e.val.map_source hx)).tendsto
  rw [e.val.left_inv hx] at ht
  filter_upwards [ht.eventually ((hm x).weak.continuousAt.eventually_ne hf)] with y hy
  obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp hy
  simp only [Function.comp_apply,F,← hr,WithBot.unbotD_coe]

theorem log_barrier_properties (hb : IsKahler b) (hm : ∀ x, LogModelAt n u x)
    (hd : Dense {x | u x ≠ ⊥}) (hl : ∀ x, UpperLeviAt b p c u x) :
    IsAnalyticSubvariety (Fin n → ℂ) {x | u x = ⊥} ∧ UpperSemicontinuous u ∧
    (∀ Ω : PositiveVolume n X,
      Integrable (fun x ↦ (u x).unbotD 0) (positiveVolumeMeasure hb Ω) ∧
      ∀ᵐ x ∂positiveVolumeMeasure hb Ω, u x ≠ ⊥) ∧
    (∀ x, u x ≠ ⊥ → ContinuousAt u x ∧
      ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (u y).unbotD 0) x) ∧
    ∀ (e : Chart n X) z, z ∈ e.val.target → u (e.val.symm z) ≠ ⊥ →
      c • metricMatrix b e z ≤ metricMatrix p e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (u y).unbotD 0) ∘ e.val.symm)) z) := by
  have hw := fun x ↦ (hm x).weak
  exact ⟨weakModel_poles hw,fun x ↦ (hw x).continuousAt.upperSemicontinuousAt,
    weakModel_volume hb hw hd,fun x hx ↦ ⟨(hw x).continuousAt,(hm x).smooth hx⟩,
    (upperLevi_iff hm).mp hl⟩

/-- On a preconnected manifold a single finite point suffices. -/
theorem weakModel_dense [PreconnectedSpace X] (hm : ∀ x, WeakModelAt n u x)
    {x : X} (hx : u x ≠ ⊥) : Dense {y | u y ≠ ⊥} := by
  apply dense_compl_analytic (weakModel_poles hm)
  intro he
  exact hx (show x ∈ {y | u y = ⊥} by rw [he]; trivial)

variable {ι : Type*} [Fintype ι] {V : Set X} {t : X → WithBot ℝ}
  {W K : ι → Set X} {φ : ι → X → WithBot ℝ}

/-- The continuous remainders in CT (2.1) survive finite gluing. -/
theorem richberg_models (hb : IsKahler b) (hc : 0 < c)
    (hopen : ∀ i, IsOpen (W i)) (hclosed : ∀ i, IsClosed (K i))
    (hsub : ∀ i, K i ⊆ W i) (hcover : ∀ x ∈ V, ∃ i, x ∈ K i)
    (hdense : V ⊆ closure {x | x ∈ V ∧ t x ≠ ⊥})
    (hres : ∀ i, EqOn (φ i) t (V ∩ W i))
    (hdiff : ∀ i j, ∀ x ∈ W i ∩ W j, DiffAt (φ i) (φ j) x)
    (hmodel : ∀ i, ∀ x ∈ W i, WeakModelAt n (φ i) x)
    (hlev : ∀ i, ∀ x ∈ W i, UpperLeviAt b p (2*c) (φ i) x) :
    ∃ (D : Set X) (u : X → WithBot ℝ), IsOpen D ∧ V ⊆ D ∧ D ⊆ ⋃ i, W i ∧
      EqOn u t V ∧ ContinuousOn u D ∧
      (∀ i, ∀ x ∈ D ∩ W i, DiffAt u (φ i) x ∧ (u x = ⊥ ↔ φ i x = ⊥)) ∧
      ∀ x ∈ D, WeakModelAt n u x ∧ UpperLeviAt b p c u x := by
  obtain ⟨D,v,ho,hs,hu,he,hv,hg,hl⟩ := richberg hb hc hopen hclosed hsub hcover
    hdense hres hdiff (fun i y hy ↦ (hmodel i y hy).continuousAt.continuousWithinAt) hlev
  refine ⟨D,v,ho,hs,hu,he,hv,hg,?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hu hx)
  exact ⟨(hmodel j x hj).transfer (hg j x ⟨hx,hj⟩).1,hl x hx⟩

end KAWA.CT
