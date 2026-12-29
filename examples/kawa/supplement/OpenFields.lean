module

public import OpenGeometry
public import CutoffError
public import LeanGeometry.KahlerRicciFlow.InitialJets
import all LeanGeometry.KahlerRicciFlow.InitialJets
public import LeanGeometry.KahlerRicciFlow.TimePrimitive
import all LeanGeometry.KahlerRicciFlow.FlowClass

/-!
# Joint regularity on translated closed metric cylinders

Tosatti, KAWA, Theorem 3.11, p. 23. The real-coordinate metric and its
difference from the initial slice both have smooth local extensions in
space and time. This gives continuity of all spatial and time derivatives,
including the endpoint derivatives within the translated interval.
In particular this supplies the joint regularity of both squared-cutoff
fields in the local nonlinear Hessian estimate.
-/

public section
noncomputable section
namespace KAWA
open Set Filter KAWA.Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder

set_option maxHeartbeats 900000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {T R : ℝ≥0} {U : Set E} {g : ℝ → E → F}
local notation "J" => Icc (0 : ℝ) (T : ℝ)

/-- Subtract the first slice without assuming any extension of the original
field outside the time interval. -/
theorem LocallySmoothOnProduct.sub_initial (h : LocallySmoothOnProduct J U g)
    (hu : IsOpen U) :
    LocallySmoothOnProduct J U (fun t y ↦ g t y - g 0 y) := by
  intro t z ht hz
  have h0 := h.contDiffOn_slice hu (show (0 : ℝ) ∈ J from ⟨le_rfl,T.coe_nonneg⟩)
  obtain ⟨G,hG,he⟩ := h t z ht hz
  refine ⟨fun p ↦ G p - g 0 p.2,
    hG.sub ((hu.contDiffOn_iff.mp h0 hz).comp (t,z) contDiffAt_snd),?_⟩
  filter_upwards [he] with p hp using congrArg (· - g 0 p.2) hp

/-- The squared cutoff is allowed to depend on time and space jointly. -/
theorem LocallySmoothOnProduct.sq_cutoff (h : LocallySmoothOnProduct J U g)
    {χ : ℝ → E → ℝ} (hc : ContDiff ℝ ∞ (fun p : ℝ × E ↦ χ p.1 p.2)) :
    LocallySmoothOnProduct J U (fun t y ↦ χ t y ^ 2 • g t y) := by
  intro t z ht hz
  obtain ⟨G,hG,he⟩ := h t z ht hz
  refine ⟨fun p ↦ χ p.1 p.2 ^ 2 • G p, (hc.contDiffAt.pow 2).smul hG,?_⟩
  filter_upwards [he] with p hp using congrArg (χ p.1 p.2 ^ 2 • ·) hp

/-- All spatial jets and all included time derivatives are continuous
jointly on the ordinary product. The grouped second and time derivatives
are given in the form used by the squared-cutoff estimate. -/
theorem LocallySmoothOnProduct.closed_fields (h : LocallySmoothOnProduct J U g)
    (hu : IsOpen U) (hT : 0 < T) (x : E) (hx : Metric.closedBall x (R : ℝ) ⊆ U) :
    let S := J ×ˢ Metric.closedBall x (R : ℝ)
    ContinuousOn (fun p : ParabolicPoint E ↦ g p.time p.space) (cylinder x R T) ∧
    ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) S ∧
    ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (g p.1) p.2) S ∧
    ContinuousOn (fun p : ℝ × E ↦ (fderiv ℝ (fderiv ℝ (g p.1)) p.2,
      derivWithin (fun t ↦ g t p.2) J p.1)) S ∧
    (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (g p.time) p.space) ∧
    ∀ j k : ℕ, ContinuousOn (fun p : ℝ × E ↦
      iteratedFDeriv ℝ k (fun y ↦ iteratedDerivWithin j (fun t ↦ g t y) J p.1) p.2) S := by
  intro S
  have hsub : S ⊆ J ×ˢ U := fun _ hp ↦ ⟨hp.1,hx hp.2⟩
  have h₀ := h.continuousOn.mono hsub
  have h₁ := h.fderiv_space hu
  have h₂ := h₁.fderiv_space hu
  have hs := uniqueDiffOn_Icc (NNReal.coe_pos.mpr hT)
  have ht := h.derivWithin_time hs
  refine ⟨h₀.comp (continuous_parabolicPoint_time.prodMk continuous_snd).continuousOn
    (fun _ hp ↦ hp), h₀,h₁.continuousOn.mono hsub,
    (h₂.continuousOn.prodMk ht.continuousOn).mono hsub,?_,?_⟩
  · intro p hp
    exact (hu.contDiffOn_iff.mp (h.contDiffOn_slice hu hp.1) (hx hp.2)).of_le (by simp)
  intro j k
  exact ((h.iteratedDerivWithin_time hs j).continuousOn_iteratedFDeriv hu k).mono hsub

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
  {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}
  {τ : ℝ≥0∞} {s : ℝ}
local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)

/-- Local smoothness after any time translation and real linear change
of coordinates, on the entire preimage of the open chart target. -/
theorem OpenDomain.IsKahlerRicciFlowOn.shifted_metric_smooth
    (hw : OpenDomain.IsKahlerRicciFlowOn w₀ w τ) (e : Chart n X) (L : EU ≃L[ℝ] V)
    (hs : 0 ≤ s) (hτ : ENNReal.ofReal (s + T) < τ) :
    LocallySmoothOnProduct J (L ⁻¹' e.val.target)
      (fun t y ↦ metricMatrix (w (s+t)) e (L y)) := by
  have hst := add_nonneg hs T.coe_nonneg
  obtain ⟨S,hS,hτ'⟩ := KAWA.IsKahlerRicciFlowOn.finite_interval hst hτ
  have hm : MapsTo (fun r : ℝ ↦ s+r) J (Ico 0 S) :=
    fun _ hz ↦ ⟨add_nonneg hs hz.1, (add_le_add_right hz.2 s).trans_lt hS.2⟩
  let A := fun p : ℝ × EU ↦ (s+p.1, L p.2)
  have ha : ContDiff ℝ ∞ A :=
    (contDiff_const.add contDiff_fst).prodMk (L.contDiff.comp contDiff_snd)
  have hA : MapsTo A (J ×ˢ (L ⁻¹' e.val.target)) (Ico 0 S ×ˢ e.val.target) :=
    fun _ h ↦ ⟨hm h.1,h.2⟩
  intro t y ht hy
  obtain ⟨G,hG,he⟩ := (hw S (hst.trans_lt hS.2) hτ').1 e _ (L y) (hm ht) hy
  have h := ha.continuous.continuousWithinAt.tendsto_nhdsWithin hA (x := (t,y))
  exact ⟨G ∘ A, hG.comp (t,y) ha.contDiffAt, h.eventually he⟩

/-- Joint continuity for the actual shifted flow, from time zero up to
the top face. Spatial regularity of every order is included. -/
theorem OpenDomain.IsKahlerRicciFlowOn.shifted_metric_fields
    (hw : OpenDomain.IsKahlerRicciFlowOn w₀ w τ) (e : Chart n X) (L : EU ≃L[ℝ] V)
    (hs : 0 ≤ s) (hτ : ENNReal.ofReal (s + T) < τ) (hT : 0 < T)
    (x : EU) (hx : MapsTo L (Metric.closedBall x (R : ℝ)) e.val.target) :
    let g := fun t y ↦ metricMatrix (w (s+t)) e (L y)
    let S := J ×ˢ Metric.closedBall x (R : ℝ)
    ContinuousOn (fun p : ParabolicPoint EU ↦ g p.time p.space) (cylinder x R T) ∧
    ContinuousOn (fun p : ℝ × EU ↦ g p.1 p.2) S ∧
    ContinuousOn (fun p : ℝ × EU ↦ fderiv ℝ (g p.1) p.2) S ∧
    ContinuousOn (fun p : ℝ × EU ↦ (fderiv ℝ (fderiv ℝ (g p.1)) p.2,
      derivWithin (fun t ↦ g t p.2) J p.1)) S ∧
    (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (g p.time) p.space) ∧
    ∀ j k : ℕ, ContinuousOn (fun p : ℝ × EU ↦
      iteratedFDeriv ℝ k (fun y ↦ iteratedDerivWithin j (fun t ↦ g t y) J p.1) p.2) S :=
  (hw.shifted_metric_smooth e L hs hτ).closed_fields
    (e.val.open_target.preimage L.continuous) hT x hx

/-- Both cutoff choices used in the local system. The second field has
zero initial data without imposing a vanishing time cutoff. In each case
the first two conjuncts are precisely the grouped continuity inputs of
the squared-system Hessian estimate. -/
theorem OpenDomain.IsKahlerRicciFlowOn.squared_metric_fields
    (hw : OpenDomain.IsKahlerRicciFlowOn w₀ w τ) (e : Chart n X) (L : EU ≃L[ℝ] V)
    (hs : 0 ≤ s) (hτ : ENNReal.ofReal (s + T) < τ) (hT : 0 < T)
    (x : EU) (hx : MapsTo L (Metric.closedBall x (R : ℝ)) e.val.target)
    (χ : ℝ → EU → ℝ) (hχ : ContDiff ℝ ∞ (fun p : ℝ × EU ↦ χ p.1 p.2)) :
    let g := fun t y ↦ metricMatrix (w (s+t)) e (L y)
    let regular := fun u : ℝ → EU → Matrix (Fin n) (Fin n) ℂ ↦
      let v := fun t y ↦ χ t y ^ 2 • u t y
      let S := J ×ˢ Metric.closedBall x (R : ℝ)
      ContinuousOn (fun p : ParabolicPoint EU ↦ v p.time p.space) (cylinder x R T) ∧
      ContinuousOn (fun p : ℝ × EU ↦ (fderiv ℝ (fderiv ℝ (v p.1)) p.2,
        derivWithin (fun t ↦ v t p.2) J p.1)) S ∧
      ContinuousOn (fun p : ℝ × EU ↦ fderiv ℝ (v p.1) p.2) S ∧
      (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (u p.time) p.space) ∧
      (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (χ p.time) p.space ∧
        HasDerivWithinAt (fun t ↦ χ t p.space)
          (derivWithin (fun t ↦ χ t p.space) J p.time) J p.time)
    regular g ∧ regular (fun t y ↦ g t y - g 0 y) := by
  intro g regular
  have hu : IsOpen (L ⁻¹' e.val.target) := e.val.open_target.preimage L.continuous
  have h (u : ℝ → EU → Matrix (Fin n) (Fin n) ℂ)
      (hf : LocallySmoothOnProduct J (L ⁻¹' e.val.target) u) : regular u := by
    obtain ⟨hv,_,hD,hj,_,_⟩ := (hf.sq_cutoff hχ).closed_fields hu hT x hx
    have h₂ := (hf.closed_fields hu hT x hx).2.2.2.2.1
    refine ⟨hv,hj,hD,h₂,?_⟩
    intro p _
    have h₁ : ContDiff ℝ ∞ (χ p.time) := hχ.comp (contDiff_const.prodMk contDiff_id)
    have h₃ : ContDiff ℝ ∞ (fun t ↦ χ t p.space) := hχ.comp (contDiff_id.prodMk contDiff_const)
    exact ⟨h₁.contDiffAt.of_le (by simp),
      ((h₃.differentiable (by simp) p.time).differentiableWithinAt).hasDerivWithinAt⟩
  have hg := hw.shifted_metric_smooth e L hs hτ
  exact ⟨h g hg,h _ (hg.sub_initial hu)⟩

private theorem slice_derivative {p : ℝ × E} {H : ℝ × E → F} (hu : IsOpen U)
    (hp : p ∈ J ×ˢ U) (hd : ContDiffAt ℝ 1 H p)
    (he : (fun q : ℝ × E ↦ g q.1 q.2) =ᶠ[𝓝[J ×ˢ U] p] H) :
    fderiv ℝ (g p.1) p.2 =
      (fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have hs : g p.1 =ᶠ[𝓝 p.2] H ∘ fun y ↦ (p.1,y) :=
    (alongSpace hp.1 hu hp.2).eventually he
  rw [hs.fderiv_eq]
  exact (hd.differentiableAt_one.hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right p.1 p.2)).fderiv

private theorem slice_eq {p : ℝ × E} {H : ℝ × E → F} (hu : IsOpen U)
    (hd : ContDiffAt ℝ 1 H p)
    (he : (fun q : ℝ × E ↦ g q.1 q.2) =ᶠ[𝓝[J ×ˢ U] p] H) :
    (fun q : ℝ × E ↦ fderiv ℝ (g q.1) q.2) =ᶠ[𝓝[J ×ˢ U] p]
      fun q ↦ (fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have h := hd.eventually (by simp)
  filter_upwards [self_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr he,
    h.filter_mono nhdsWithin_le_nhds] with q hq heq hq' using slice_derivative hu hq hq' heq

private theorem closed_jets_at {p : ℝ × E} {H : ℝ × E → F} (hu : IsOpen U)
    (hT : 0 < T) (hp : p ∈ J ×ˢ U) (hd : ContDiffAt ℝ 2 H p)
    (he : (fun q : ℝ × E ↦ g q.1 q.2) =ᶠ[𝓝[J ×ˢ U] p] H) :
    ContinuousWithinAt (fun q : ℝ × E ↦ g q.1 q.2) (J ×ˢ U) p ∧
    ContinuousWithinAt (fun q : ℝ × E ↦ (fderiv ℝ (fderiv ℝ (g q.1)) q.2,
      derivWithin (fun t ↦ g t q.2) J q.1)) (J ×ˢ U) p ∧
    ContinuousWithinAt (fun q : ℝ × E ↦ fderiv ℝ (g q.1) q.2) (J ×ˢ U) p := by
  let L := ContinuousLinearMap.inr ℝ ℝ E
  let H₁ := fun q ↦ (fderiv ℝ H q).comp L
  have h₁ : ContDiffAt ℝ 1 H p := hd.of_le (by norm_num)
  have hD := hd.fderiv_right (m := 1) (by norm_num)
  have hH₁ : ContDiffAt ℝ 1 H₁ p := hD.clm_comp contDiffAt_const
  have he₁ := slice_eq hu h₁ he
  have he₂ := slice_eq (g := fun t ↦ fderiv ℝ (g t)) hu hH₁ he₁
  have h₂ : ContinuousAt (fun q ↦ (fderiv ℝ H₁ q).comp L) p :=
    (hH₁.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_comp continuousAt_const
  have ht : (fun q : ℝ × E ↦ derivWithin (fun t ↦ g t q.2) J q.1) =ᶠ[𝓝[J ×ˢ U] p]
      fun q ↦ fderiv ℝ H q (1,0) := by
    filter_upwards [self_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr he,
      (h₁.eventually (by simp)).filter_mono nhdsWithin_le_nhds] with q hq heq hq'
    have hh := (hq'.differentiableAt_one.hasFDerivAt.comp q.1
      (hasFDerivAt_prodMk_left q.1 q.2)).hasDerivAt
    exact (hh.hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      ((alongTime hq.2).eventually heq) hq.1).derivWithin
      (uniqueDiffOn_Icc (NNReal.coe_pos.mpr hT) _ hq.1)
  have htime : ContinuousAt (fun q ↦ fderiv ℝ H q (1,0)) p :=
    hD.continuousAt.clm_apply continuousAt_const
  exact ⟨hd.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem he hp,
    (h₂.continuousWithinAt.congr_of_eventuallyEq_of_mem he₂ hp).prodMk
      (htime.continuousWithinAt.congr_of_eventuallyEq_of_mem ht hp),
    hH₁.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem he₁ hp⟩

/-- Regularity for subtracting a prescribed spatial profile. No smooth
extension of the profile beyond the chart cylinder is needed. Two
derivatives at the points of the closed ball suffice. -/
theorem OpenDomain.IsKahlerRicciFlowOn.squared_metric_profile
    (hw : OpenDomain.IsKahlerRicciFlowOn w₀ w τ) (e : Chart n X) (L : EU ≃L[ℝ] V)
    (hs : 0 ≤ s) (hτ : ENNReal.ofReal (s + T) < τ) (hT : 0 < T)
    (x : EU) (hx : MapsTo L (Metric.closedBall x (R : ℝ)) e.val.target)
    (χ : ℝ → EU → ℝ) (hχ : ContDiff ℝ 2 (fun p : ℝ × EU ↦ χ p.1 p.2))
    (b : EU → Matrix (Fin n) (Fin n) ℂ)
    (hb : ∀ y ∈ Metric.closedBall x (R : ℝ), ContDiffAt ℝ 2 b y) :
    let u := fun t y ↦ metricMatrix (w (s+t)) e (L y) - b y
    let v := fun t y ↦ χ t y ^ 2 • u t y
    let S := J ×ˢ Metric.closedBall x (R : ℝ)
    ContinuousOn (fun p : ParabolicPoint EU ↦ v p.time p.space) (cylinder x R T) ∧
    ContinuousOn (fun p : ℝ × EU ↦ (fderiv ℝ (fderiv ℝ (v p.1)) p.2,
      derivWithin (fun t ↦ v t p.2) J p.1)) S ∧
    ContinuousOn (fun p : ℝ × EU ↦ fderiv ℝ (v p.1) p.2) S ∧
    (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (u p.time) p.space) ∧
    (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (χ p.time) p.space ∧
      HasDerivWithinAt (fun t ↦ χ t p.space)
        (derivWithin (fun t ↦ χ t p.space) J p.time) J p.time) := by
  intro u v S
  let U := L ⁻¹' e.val.target
  have hu : IsOpen U := e.val.open_target.preimage L.continuous
  have hsub : S ⊆ J ×ˢ U := fun _ hp ↦ ⟨hp.1,hx hp.2⟩
  have hg := hw.shifted_metric_smooth e L hs hτ
  have hj (p : ℝ × EU) (hp : p ∈ S) :
      ContinuousWithinAt (fun q : ℝ × EU ↦ v q.1 q.2) S p ∧
      ContinuousWithinAt (fun q : ℝ × EU ↦ (fderiv ℝ (fderiv ℝ (v q.1)) q.2,
        derivWithin (fun t ↦ v t q.2) J q.1)) S p ∧
      ContinuousWithinAt (fun q : ℝ × EU ↦ fderiv ℝ (v q.1) q.2) S p := by
    obtain ⟨G,hG,he⟩ := hg p.1 p.2 hp.1 (hx hp.2)
    let H := fun q : ℝ × EU ↦ χ q.1 q.2 ^ 2 • (G q - b q.2)
    have hH : ContDiffAt ℝ 2 H p := (hχ.contDiffAt.pow 2).smul
      ((hG.of_le (by simp)).sub ((hb p.2 hp.2).comp p contDiffAt_snd))
    have he' : (fun q : ℝ × EU ↦ v q.1 q.2) =ᶠ[𝓝[J ×ˢ U] p] H := by
      filter_upwards [he] with q hq using congrArg (fun M ↦ χ q.1 q.2 ^ 2 • (M - b q.2)) hq
    have h := closed_jets_at (g := v) hu hT (hsub hp) hH he'
    exact ⟨h.1.mono hsub,h.2.1.mono hsub,h.2.2.mono hsub⟩
  have hc : ContinuousOn (fun q : ℝ × EU ↦ v q.1 q.2) S := fun p hp ↦ (hj p hp).1
  refine ⟨hc.comp (continuous_parabolicPoint_time.prodMk continuous_snd).continuousOn
    (fun _ hp ↦ hp),fun p hp ↦ (hj p hp).2.1,fun p hp ↦ (hj p hp).2.2,?_,?_⟩
  · intro p hp
    exact ((hg.closed_fields hu hT x hx).2.2.2.2.1 p hp).sub (hb p.space hp.2)
  intro p _
  have h₁ : ContDiff ℝ 2 (χ p.time) := hχ.comp (contDiff_const.prodMk contDiff_id)
  have h₂ : ContDiff ℝ 2 (fun t ↦ χ t p.space) := hχ.comp (contDiff_id.prodMk contDiff_const)
  exact ⟨h₁.contDiffAt,
    ((h₂.differentiable (by norm_num) p.time).differentiableWithinAt).hasDerivWithinAt⟩

end KAWA
