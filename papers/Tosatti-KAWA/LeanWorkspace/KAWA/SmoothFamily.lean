module

public import LeanWorkspace.KAWA.KahlerVolume
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Joint regularity for metric families in KAWA §3

At an included time endpoint all smoothness is expressed by local
extension. The represented function may have arbitrary values at times
outside its interval. Spatial derivatives are taken on open chart targets.
-/

public section

namespace KAWA

open Set Filter
open scoped Topology Manifold ContDiff

section General

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A smooth local extension in both variables at every point of the product.
Only the values within the product are prescribed. -/
@[expose] def LocallySmoothOnProduct (s : Set ℝ) (u : Set E) (f : ℝ → E → F) : Prop :=
  ∀ t z, t ∈ s → z ∈ u → ∃ G : ℝ × E → F, ContDiffAt ℝ ∞ G (t,z) ∧
    (fun p ↦ f p.1 p.2) =ᶠ[𝓝[s ×ˢ u] (t,z)] G

namespace LocallySmoothOnProduct

variable {s : Set ℝ} {u : Set E} {f : ℝ → E → F}

/-- The extension property implies joint continuity, including time endpoints. -/
theorem continuousOn (h : LocallySmoothOnProduct s u f) :
    ContinuousOn (fun p : ℝ × E ↦ f p.1 p.2) (s ×ˢ u) := by
  rintro ⟨t,z⟩ hp
  obtain ⟨G, hG, he⟩ := h t z hp.1 hp.2
  exact hG.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem he hp

/-- Smooth postcomposition preserves the extension property. -/
theorem comp (h : LocallySmoothOnProduct s u f) {g : F → H} (hg : ContDiff ℝ ∞ g) :
    LocallySmoothOnProduct s u (fun t ↦ g ∘ f t) := by
  intro t z ht hz
  obtain ⟨G, hG, he⟩ := h t z ht hz
  exact ⟨g ∘ G, hg.contDiffAt.comp (t,z) hG, he.fun_comp g⟩

/-- Differentiating in space keeps a local joint extension. The time set
can be arbitrary, because the differentiation stays on a fixed time slice. -/
theorem fderiv_space (h : LocallySmoothOnProduct s u f) (hu : IsOpen u) :
    LocallySmoothOnProduct s u (fun t ↦ fderiv ℝ (f t)) := by
  intro t z ht hz
  obtain ⟨G, hG, he⟩ := h t z ht hz
  let L := ContinuousLinearMap.inr ℝ ℝ E
  refine ⟨fun p ↦ (fderiv ℝ G p).comp L,
    (hG.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const, ?_⟩
  have hg := (hG.of_le (m := 1) (by simp)).eventually (by simp)
  filter_upwards [eventually_eventually_nhdsWithin.mpr he, self_mem_nhdsWithin,
    hg.filter_mono nhdsWithin_le_nhds] with p hp hp' hgp
  have hi : Tendsto (fun y ↦ (p.1, y)) (𝓝 p.2) (𝓝[s ×ˢ u] p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_const.prodMk continuous_id).continuousAt
    · exact (hu.eventually_mem hp'.2).mono fun y hy ↦ ⟨hp'.1, hy⟩
  have hslice : f p.1 =ᶠ[𝓝 p.2] G ∘ fun y ↦ (p.1, y) := hi.eventually hp
  rw [hslice.fderiv_eq]
  exact (hgp.differentiableAt_one.hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right p.1 p.2)).fderiv

/-- All orders, including order zero, have local extensions. -/
theorem iteratedFDeriv_space (h : LocallySmoothOnProduct s u f) (hu : IsOpen u) (k : ℕ) :
    LocallySmoothOnProduct s u (fun t ↦ iteratedFDeriv ℝ k (f t)) := by
  induction k with
  | zero =>
    exact h.comp (continuousMultilinearCurryFin0 ℝ E F).symm.contDiff
  | succ k ih =>
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F).symm
    exact (ih.fderiv_space hu).comp (g := L) (by
      exact LinearIsometryEquiv.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E [×k]→L[ℝ] F)
        (F := E [×k + 1]→L[ℝ] F) L)

/-- Joint continuity of spatial derivatives on a product with open spatial factor. -/
theorem continuousOn_iteratedFDeriv (h : LocallySmoothOnProduct s u f) (hu : IsOpen u) (k : ℕ) :
    ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (f p.1) p.2) (s ×ˢ u) :=
  (h.iteratedFDeriv_space hu k).continuousOn

end LocallySmoothOnProduct

end General

section Metrics

open scoped Matrix.Norms.Elementwise

local notation "V(" m ")" => (Fin m → ℂ)

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]

/-- Smoothness of a time-dependent family of metric coefficients on
`[0,T)`, expressed by local extension in every coordinate chart.
Positivity is a separate requirement. -/
@[expose] def SmoothMetricFamily (w : ℝ → ↥(closedForms n X)) (T : ℝ) : Prop :=
  ∀ e : Chart n X, LocallySmoothOnProduct (Ico 0 T) e.val.target (fun t ↦ metricMatrix (w t) e)

private theorem smooth_det_re {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → Matrix (Fin n) (Fin n) ℂ} {p : E} (hG : ContDiffAt ℝ ∞ G p) :
    ContDiffAt ℝ ∞ (fun q ↦ (G q).det.re) p := by
  have he (i j : Fin n) : ContDiffAt ℝ ∞ (fun q ↦ G q i j) p := by
    change ContDiffAt ℝ ∞ (fun q ↦ (G q : Fin n → Fin n → ℂ)) p at hG
    exact contDiffAt_pi.mp (contDiffAt_pi.mp hG i) j
  have hd : ContDiffAt ℝ ∞ (fun q ↦ (G q).det) p := by
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul
      (contDiffAt_prod fun i _ ↦ he (σ i) i)
  exact Complex.reCLM.contDiff.contDiffAt.comp p hd

namespace SmoothMetricFamily

variable [IsManifold 𝓘(ℂ, V(n)) ω X] [CompactSpace X] [T2Space X]
  {w : ℝ → ↥(closedForms n X)} {T : ℝ}

/-- The logarithm of the Kähler volume relative to a fixed positive volume
inherits local space-time extensions, even at the initial time. -/
theorem locallySmooth_kahlerLog (h : SmoothMetricFamily w T)
    (hw : ∀ t ∈ Ico 0 T, IsKahler (w t)) (Ω : PositiveVolume n X) (e : Chart n X) :
    LocallySmoothOnProduct (Ico 0 T) e.val.target
      (fun t z ↦ kahlerLog (w t) Ω (e.val.symm z)) := by
  intro t z ht hz
  obtain ⟨G, hG, he⟩ := h e t z ht hz
  have heq : metricMatrix (w t) e z = G (t,z) := he.eq_of_nhdsWithin ⟨ht, hz⟩
  have hp : 0 < (G (t,z)).det.re := by
    rw [← heq]
    exact metricMatrix_det_pos (hw t ht) e hz
  have hd : ContDiffAt ℝ ∞ (fun p : ℝ × V(n) ↦ Ω.density e p.2) (t,z) :=
    (Ω.smooth e z hz).comp (t,z) contDiffAt_snd
  have hD := Ω.positive e z hz
  refine ⟨fun p ↦ Real.log ((n.factorial : ℝ) * (G p).det.re / Ω.density e p.2), ?_, ?_⟩
  · exact (((contDiffAt_const (c := (n.factorial : ℝ))).mul
      (smooth_det_re hG)).div hd hD.ne').log
        (div_pos (mul_pos (factorial_pos_real n) hp) hD).ne'
  · filter_upwards [he, self_mem_nhdsWithin] with p hp' hp''
    rw [kahlerLog_chart (hw _ hp''.1) Ω e hp''.2, hp']

/-- Joint continuity of every spatial Fréchet derivative, including degree zero. -/
theorem continuousOn_iteratedFDeriv_kahlerLog (h : SmoothMetricFamily w T)
    (hw : ∀ t ∈ Ico 0 T, IsKahler (w t)) (Ω : PositiveVolume n X)
    (e : Chart n X) (k : ℕ) :
    ContinuousOn (fun p : ℝ × V(n) ↦
      iteratedFDeriv ℝ k (fun y ↦ kahlerLog (w p.1) Ω (e.val.symm y)) p.2)
      (Ico 0 T ×ˢ e.val.target) :=
  (h.locallySmooth_kahlerLog hw Ω e).continuousOn_iteratedFDeriv e.val.open_target k

/-- The same assertion on the intrinsic product domain, where the proof
of positivity required for each Kähler volume is available. -/
theorem continuous_iteratedFDeriv_volumeLogRatio (h : SmoothMetricFamily w T)
    (hw : ∀ t ∈ Ico 0 T, IsKahler (w t)) (Ω : PositiveVolume n X)
    (e : Chart n X) (k : ℕ) :
    Continuous (fun p : ↥(Ico 0 T) × ↥(e.val.target) ↦
      iteratedFDeriv ℝ k
        (fun y ↦ volumeLogRatio (kahlerVolume (w p.1.val) (hw _ p.1.property)) Ω (e.val.symm y))
        p.2.val) := by
  let j := fun p : ↥(Ico 0 T) × ↥(e.val.target) ↦ (p.1.val, p.2.val)
  have hj : Continuous j :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hc := (h.continuousOn_iteratedFDeriv_kahlerLog hw Ω e k).comp_continuous hj
    (fun p ↦ ⟨p.1.property, p.2.property⟩)
  apply hc.congr
  intro p
  simp only [j, Function.comp_apply, kahlerLog_eq (hw _ p.1.property) Ω]

omit [IsManifold 𝓘(ℂ, V(n)) ω X] [CompactSpace X] [T2Space X] in
private theorem continuousOn_of_chart_restrictions {Y : Type*} [TopologicalSpace Y]
    (f : X × ℝ → Y)
    (hf : ∀ e : Chart n X, ContinuousOn (fun q : ℝ × V(n) ↦ f (e.val.symm q.2, q.1))
      (Ico 0 T ×ˢ e.val.target)) :
    ContinuousOn f (univ ×ˢ Ico 0 T) := by
  rintro ⟨x,t⟩ hp
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  let j := fun p : X × ℝ ↦ (p.2, e.val p.1)
  have hj : ContinuousAt j (x,t) :=
    continuous_snd.continuousAt.prodMk ((e.val.continuousAt hx).comp continuous_fst.continuousAt)
  have hu : ∀ᶠ p in 𝓝[univ ×ˢ Ico 0 T] (x,t), p.1 ∈ e.val.source :=
    (continuous_fst.continuousAt.continuousWithinAt).eventually
      (e.val.open_source.eventually_mem hx)
  have hj' : Tendsto j (𝓝[univ ×ˢ Ico 0 T] (x,t)) (𝓝[Ico 0 T ×ˢ e.val.target] (j (x,t))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hj.continuousWithinAt, ?_⟩
    filter_upwards [hu, self_mem_nhdsWithin] with p hp' hp''
    exact ⟨hp''.2, e.val.map_source hp'⟩
  have hc := hf e (j (x,t))
    ⟨hp.2, e.val.map_source hx⟩
  have hc' : ContinuousWithinAt (fun p : X × ℝ ↦ f (e.val.symm (e.val p.1), p.2))
      (univ ×ˢ Ico 0 T) (x,t) := hc.tendsto.comp hj'
  apply hc'.congr_of_eventuallyEq_of_mem _ hp
  exact hu.mono fun p hp' ↦ by simp only [e.val.left_inv hp']

/-- The logarithmic density ratio is continuous on the original product
of the manifold and the half-open time interval. -/
theorem continuousOn_kahlerLog (h : SmoothMetricFamily w T)
    (hw : ∀ t ∈ Ico 0 T, IsKahler (w t)) (Ω : PositiveVolume n X) :
    ContinuousOn (fun p : X × ℝ ↦ kahlerLog (w p.2) Ω p.1) (univ ×ˢ Ico 0 T) := by
  exact continuousOn_of_chart_restrictions (n := n) _
    (fun e ↦ (h.locallySmooth_kahlerLog hw Ω e).continuousOn)

end SmoothMetricFamily

end Metrics

end KAWA
