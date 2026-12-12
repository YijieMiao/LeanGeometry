module

public import LeanWorkspace.KAWA.Volume
public import LeanWorkspace.KAWA.LogJacobian
public import LeanWorkspace.KAWA.KahlerClass
import Mathlib.Tactic.Abel

/-! # KAWA §2.2. Descent of −i∂∂̄ log f and independence of the class -/

public section

namespace KAWA

open Set Filter Matrix
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]

/-- Local differential operator in affine coordinates. -/
noncomputable abbrev localDDC (g : V(n) → ℝ) :=
  extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ g y))

theorem localDDC_congr {g h : V(n) → ℝ} {z : V(n)} (he : g =ᶠ[𝓝 z] h) :
    localDDC g z = localDDC h z :=
  ((he.fderiv (𝕜 := ℝ)).fun_comp (dC (Fin n))).extDeriv_eq

theorem localDDC_sub {g h : V(n) → ℝ} {z : V(n)}
    (hg : ContDiffAt ℝ 2 g z) (hh : ContDiffAt ℝ 2 h z) :
    localDDC (g - h) z = localDDC g z - localDDC h z := by
  have hneg : ContDiffAt ℝ 2 (-h) z := hh.neg
  unfold localDDC
  rw [sub_eq_add_neg, sub_eq_add_neg, extDeriv_dC_add hg hneg,
    ← neg_one_smul ℝ h, extDeriv_dC_smul, neg_one_smul]

/-- Before the sign in the Ricci convention. -/
@[expose] noncomputable def densityCurvature (Ω : PositiveVolume n X) : RawForm n X := by
  classical
  exact fun e z ↦ if z ∈ e.val.target then localDDC (Real.log ∘ Ω.density e) z else 0

theorem densityCurvature_apply (Ω : PositiveVolume n X) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) :
    densityCurvature Ω e z = localDDC (Real.log ∘ Ω.density e) z := by
  simp only [densityCurvature, ite_eq_left hz]

variable [IsManifold 𝓘(ℂ, V(n)) ω X]

/-- On an overlap the extra logarithm is pluriharmonic. -/
theorem densityCurvature_change (Ω : PositiveVolume n X) (e f : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) :
    densityCurvature Ω e z =
      localDDC ((Real.log ∘ Ω.density f) ∘ (f.val ∘ e.val.symm)) z := by
  have hj := chartJac_holomorphic e f hz hx
  have hn := chartJac_ne_zero e f hz hx
  have hf := volume_log_smooth Ω f (f.val.map_source hx)
  have ht := ((chart_change_contDiffAt e f hz hx).of_le (m := ∞) (by simp)).restrict_scalars ℝ
  have he : Real.log ∘ Ω.density e =ᶠ[𝓝 z]
      (fun y ↦ Real.log (Complex.normSq (chartJac e f y))) +
        ((Real.log ∘ Ω.density f) ∘ (f.val ∘ e.val.symm)) := by
    filter_upwards [e.val.open_target.eventually_mem hz, (e.val.continuousAt_symm hz).tendsto.eventually
      (f.val.open_source.eventually_mem hx)] with y hy hy'
    exact volume_log_change Ω e f hy hy'
  rw [densityCurvature_apply Ω e hz, localDDC_congr he]
  unfold localDDC
  rw [extDeriv_dC_add ((contDiffAt_log_normSq hj hn).of_le (by simp))
    ((hf.comp z ht).of_le (by simp)), extDeriv_dC_log_normSq_zero hj hn, zero_add]

theorem densityCurvature_mem (Ω : PositiveVolume n X) :
    densityCurvature Ω ∈ closedForms n X := by
  refine ⟨?_, ?_, ?_⟩
  · intro e z hz
    simp only [densityCurvature, ite_eq_right hz]
  · intro e z hz
    have h := volume_log_smooth Ω e hz
    have h₂ := h.of_le (m := 2) (by simp)
    have he : densityCurvature Ω e =ᶠ[𝓝 z] localDDC (Real.log ∘ Ω.density e) :=
      (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ densityCurvature_apply Ω e hy
    refine ⟨(contDiffAt_extDeriv_dC h).congr_of_eventuallyEq he, ?_,
      leviMatrix (fderiv ℝ (fderiv ℝ (Real.log ∘ Ω.density e)) z), isHermitian_leviMatrix h₂, ?_⟩
    · rw [he.extDeriv_eq]
      exact extDeriv_extDeriv_dC_at (h.of_le (by simp))
    · intro u v
      rw [he.eq_of_nhds, localDDC, extDeriv_dC_eq h₂, dotProduct_leviMatrix]
  · intro e f z hz hx u v
    rw [densityCurvature_change Ω e f hz hx, densityCurvature_apply Ω f (f.val.map_source hx)]
    exact extDeriv_dC_comp_complex ((volume_log_smooth Ω f (f.val.map_source hx)).of_le (by simp))
      ((chart_change_contDiffAt e f hz hx).of_le (by simp)) u v

/-- Ricci form of any positive volume. Compatibility and closedness are proved above. -/
@[expose] noncomputable def ricciVolume (Ω : PositiveVolume n X) : ↥(closedForms n X) :=
  -⟨densityCurvature Ω, densityCurvature_mem Ω⟩

theorem ricciVolume_apply (Ω : PositiveVolume n X) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) :
    (ricciVolume Ω).val e z = -localDDC (Real.log ∘ Ω.density e) z :=
  congrArg Neg.neg (densityCurvature_apply Ω e hz)

omit [IsManifold 𝓘(ℂ, V(n)) ω X] in
theorem closedForm_ext {α β : ↥(closedForms n X)}
    (h : ∀ e z, z ∈ e.val.target → α.val e z = β.val e z) : α = β := by
  apply Subtype.ext
  funext e z
  by_cases hz : z ∈ e.val.target
  · exact h e z hz
  · rw [α.property.1 e z hz, β.property.1 e z hz]

theorem ricciVolume_sub (Ω Θ : PositiveVolume n X) :
    ricciVolume Ω - ricciVolume Θ = ddC n X (volumeLogRatio Θ Ω) := by
  apply closedForm_ext
  intro e z hz
  have he : volumeLogRatio Θ Ω ∘ e.val.symm =ᶠ[𝓝 z]
      (Real.log ∘ Θ.density e) - (Real.log ∘ Ω.density e) :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ logDensityDiff_chart Θ Ω e hy
  change (ricciVolume Ω).val e z - (ricciVolume Θ).val e z = _
  rw [ricciVolume_apply Ω e hz, ricciVolume_apply Θ e hz, ddC_apply _ e hz]
  change _ = localDDC _ z
  rw [localDDC_congr he, localDDC_sub ((volume_log_smooth Θ e hz).of_le (by simp))
    ((volume_log_smooth Ω e hz).of_le (by simp))]
  abel

theorem ricciVolume_scale (Ω : PositiveVolume n X)
    (φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯) :
    ricciVolume (scaleVolume Ω φ) = ricciVolume Ω - ddC n X φ := by
  have h := ricciVolume_sub Ω (scaleVolume Ω φ)
  rw [volumeLogRatio_scale] at h
  rw [← h]
  abel

theorem ricciVolume_class_eq (Ω Θ : PositiveVolume n X) :
    classOf n X (ricciVolume Ω) = classOf n X (ricciVolume Θ) := by
  apply (class_eq_iff n X _ _).mpr
  exact ⟨volumeLogRatio Θ Ω, by rw [← ricciVolume_sub]; abel⟩

end KAWA
