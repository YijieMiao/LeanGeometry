module

public import KawaQin.NegativeMass
public import KawaQin.Gradient
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Negative-class flow and smooth tensor cluster points

The complex Laplacian is self-adjoint for the Riemannian measure.
This identifies the distributional limit of every metric trace and, in
particular, controls cluster points without differentiating the limit
of the potentials. No precompactness theorem is asserted here.
-/

public section
namespace KAWA
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ χ a b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
local notation "J" => realEuclideanModel n
local notation "μ(" h ")" => riemannianVolumeMeasure J X (realMetric h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Green's second identity for the complex Laplacian in the KAWA convention. -/
theorem integral_mul_complexLaplacian_comm (ha : IsKahler a) (f g : FunR) :
    (∫ x, f x * complexLaplacian ha g x ∂μ(ha)) =
      ∫ x, g x * complexLaplacian ha f x ∂μ(ha) := by
  let : IsFiniteMeasure μ(ha) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let W (u v : FunR) := sectionSmul (I := J) (smoothRealModelEquiv u)
    (smoothRealModelEquiv u).contMDiff (gradG (I := J) (realMetric ha) (smoothRealModelEquiv v))
  let D (u v : FunR) := Local.Formula.divergenceG (I := J) (realMetric ha) (W u v)
  have hc (u v : FunR) : Integrable (D u v) μ(ha) :=
    (Local.divergence_g_contMDiff (realMetric ha) (W u v)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi (u v : FunR) : (∫ x, D u v x ∂μ(ha)) = 0 :=
    Global.integral_divergence_eq_zero_of_compact (realMetric ha) (W u v)
  have ht (u v : FunR) : Integrable (fun x ↦ u x * complexLaplacian ha v x) μ(ha) :=
    (u.contMDiff.continuous.mul (complexLaplacian ha v).contMDiff.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (x : X) : D f g x - D g f x =
      2 * (f x * complexLaplacian ha g x - g x * complexLaplacian ha f x) := by
    unfold D W
    rw [Global.divergence_g_smoothSmul,Global.divergence_g_smoothSmul,
      divergenceG_gradG_eq_twice_complexLaplacian,divergenceG_gradG_eq_twice_complexLaplacian,
      tangentSectionAction_eq_inner_grad_g (realMetric ha) (smoothRealModelEquiv f),
      tangentSectionAction_eq_inner_grad_g (realMetric ha) (smoothRealModelEquiv g),
      inner_grad_g_symm (realMetric ha) (smoothRealModelEquiv g) (smoothRealModelEquiv f)]
    change f x * _ + _ - (g x * _ + _) = _
    ring
  have h : (∫ x, D f g x - D g f x ∂μ(ha)) = 0 := by
    rw [integral_sub (hc _ _) (hc _ _),hi,hi,sub_zero]
  simp_rw [he] at h
  rw [integral_const_mul,integral_sub (ht _ _) (ht _ _)] at h
  exact sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero two_ne_zero h)

private noncomputable def tracePairing (ha : IsKahler a) (f : FunR) :
    ↥(closedForms n X) →ₗ[ℝ] ℝ := by
  let : IsFiniteMeasure μ(ha) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hi (v : ↥(closedForms n X)) : Integrable (fun x ↦ f x * metricTrace ha v x) μ(ha) :=
    (f.contMDiff.continuous.mul (metricTrace ha v).contMDiff.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨⟨fun v ↦ ∫ x, f x * metricTrace ha v x ∂μ(ha), ?_⟩, ?_⟩
  · intro b c
    rw [map_add]
    change (∫ x, f x * (metricTrace ha b x + metricTrace ha c x) ∂μ(ha)) = _
    simp_rw [mul_add]
    exact integral_add (hi b) (hi c)
  · intro r b
    change (∫ x, f x * metricTrace ha (r • b) x ∂μ(ha)) =
      r * ∫ x, f x * metricTrace ha b x ∂μ(ha)
    rw [map_smul]
    change (∫ x, f x * (r * metricTrace ha b x) ∂μ(ha)) =
      r * ∫ x, f x * metricTrace ha b x ∂μ(ha)
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_left_comm _ _ _)

private theorem tracePairing_apply (ha : IsKahler a) (f : FunR) (v : ↥(closedForms n X)) :
    tracePairing ha f v = ∫ x, f x * metricTrace ha v x ∂μ(ha) := rfl

private theorem paired_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (ha : IsKahler a) (f : FunR) {u : ι → X → ℝ} {L : X → ℝ}
    (hc : ∀ t, Continuous (u t)) (hu : ∀ x, Tendsto (fun t ↦ u t x) l (𝓝 (L x)))
    (hb : ∃ C : ℝ, ∀ᶠ t in l, ∀ x, ‖u t x‖ ≤ C) :
    Tendsto (fun t ↦ ∫ x, f x * u t x ∂μ(ha)) l (𝓝 (∫ x, f x * L x ∂μ(ha))) := by
  let : IsFiniteMeasure μ(ha) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn f.contMDiff.continuous.continuousOn
  obtain ⟨C,hC⟩ := hb
  apply tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun t ↦ (f.contMDiff.continuous.mul (hc t)).aestronglyMeasurable)
    _ (Eventually.of_forall fun x ↦ (hu x).const_mul (f x))
  refine ⟨A*C,?_⟩
  filter_upwards [hC] with t ht
  refine Eventually.of_forall fun x ↦ ?_
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul (hA x (mem_univ x)) (ht x) (norm_nonneg _) ((norm_nonneg _).trans (hA x (mem_univ x)))

/-- A continuous uniform limit of the potentials determines the weak limit
of all trace pairings, for any fixed Kähler metric and any smooth test function. -/
theorem normalized_trace_integral_tendsto {φ : ℝ → FunR} {L : X → ℝ}
    (hform : ∀ t : ℝ, 0 ≤ t →
      w t = Real.exp (-t) • w₀ + (1-Real.exp (-t)) • χ + ddC n X (φ t))
    (hL : Continuous L) (hφ : TendstoUniformly (fun t x ↦ φ t x) L atTop)
    (ha : IsKahler a) (f : FunR) :
    Tendsto (fun t ↦ ∫ x, f x * metricTrace ha (w t) x ∂μ(ha)) atTop
      (𝓝 ((∫ x, f x * metricTrace ha χ x ∂μ(ha)) +
        ∫ x, complexLaplacian ha f x * L x ∂μ(ha))) := by
  have hb : ∃ C : ℝ, ∀ᶠ t in atTop, ∀ x, ‖φ t x‖ ≤ C := by
    obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn hL.continuousOn
    refine ⟨A+1,?_⟩
    filter_upwards [Metric.tendstoUniformly_iff.mp hφ 1 one_pos] with t ht x
    have hd := ht x
    rw [dist_comm,dist_eq_norm] at hd
    linarith only [norm_sub_norm_le (φ t x) (L x),hd,hA x (mem_univ _)]
  have h := paired_tendsto (u := fun t x ↦ φ t x) ha (complexLaplacian ha f)
    (fun t ↦ (φ t).contMDiff.continuous) hφ.tendsto_at hb
  have hE := Real.tendsto_exp_neg_atTop_nhds_zero
  have ht := ((hE.mul_const (tracePairing ha f w₀)).add
    ((hE.const_sub 1).mul_const (tracePairing ha f χ))).add h
  rw [zero_mul,sub_zero,one_mul,zero_add,tracePairing_apply ha f χ] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t htt
  rw [← tracePairing_apply ha f (w t),hform _ htt,map_add,map_add,map_smul,map_smul,
    tracePairing_apply ha f (ddC n X (φ t)),← complexLaplacian_eq_trace,
    integral_mul_complexLaplacian_comm ha f (φ t)]
  exact congrArg (_ + ·) (integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _))

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem tensor_limit_matrix {seq : ℕ → ↥(closedForms n X)}
    (e : Chart n X) (z : V)
    (h : Tendsto (fun k ↦ (seq k).val e z) atTop (𝓝 (b.val e z))) :
    Tendsto (fun k ↦ metricMatrix (seq k) e z) atTop (𝓝 (metricMatrix b e z)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have he (v : V) : Tendsto (fun k ↦ ((seq k).val e z ![Pi.single i 1,v] / 2 : ℝ))
      atTop (𝓝 (b.val e z ![Pi.single i 1,v] / 2)) :=
    (((ContinuousAlternatingMap.apply ℝ V ℝ ![Pi.single i 1,v]).continuous.tendsto _).comp h).div_const 2
  exact ((Complex.continuous_ofReal.tendsto _).comp (he (Complex.I • Pi.single j 1))).add
    (((Complex.continuous_ofReal.tendsto _).comp (he (Pi.single j 1))).mul_const Complex.I)

private theorem tensor_limit_trace {seq : ℕ → ↥(closedForms n X)} (ha : IsKahler a)
    (h : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Tendsto (fun k ↦ (seq k).val e z) atTop (𝓝 (b.val e z))) (x : X) :
    Tendsto (fun k ↦ metricTrace ha (seq k) x) atTop (𝓝 (metricTrace ha b x)) := by
  let e := achart V x
  have hz : e.val x ∈ e.val.target := e.val.map_source (mem_chart_source V x)
  let A := (metricMatrix a e (e.val x))⁻¹
  have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (A * M).trace.re) :=
    Complex.continuous_re.comp ((continuous_const.matrix_mul continuous_id).matrix_trace)
  exact (hc.tendsto _).comp (tensor_limit_matrix (seq := seq) e _ (h e _ hz))

private theorem tensor_limit_log {seq : ℕ → ↥(closedForms n X)} (hb : IsKahler b)
    (h : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Tendsto (fun k ↦ (seq k).val e z) atTop (𝓝 (b.val e z))) (Ω : PositiveVolume n X) (x : X) :
    Tendsto (fun k ↦ kahlerLog (seq k) Ω x) atTop (𝓝 (kahlerLog b Ω x)) := by
  let e := achart V x
  have hz : e.val x ∈ e.val.target := e.val.map_source (mem_chart_source V x)
  have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.det.re) :=
    Complex.continuous_re.comp continuous_id.matrix_det
  have hdet := (hc.tendsto _).comp (tensor_limit_matrix (seq := seq) e _ (h e _ hz))
  exact ((hdet.const_mul (n.factorial : ℝ)).div_const (Ω.density e (e.val x))).log
    (div_pos (mul_pos (factorial_pos_real n) (metricMatrix_det_pos hb e hz))
      (Ω.positive e _ hz)).ne'

private theorem zero_of_tracePairings (h₀ : IsKahler w₀)
    (he : ∀ (a : ↥(closedForms n X)) (ha : IsKahler a) (f : FunR), tracePairing ha f b = 0) :
    b = 0 := by
  have htr (a : ↥(closedForms n X)) (ha : IsKahler a) : metricTrace ha b = 0 := by
    let : IsFiniteMeasure μ(ha) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
    let : (μ(ha)).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
    let f := metricTrace ha b
    apply ContMDiffMap.ext
    intro x
    change f x = 0
    by_contra hx
    have hc : Continuous (fun y ↦ f y * f y) :=
      f.contMDiff.continuous.mul f.contMDiff.continuous
    have hp := integral_pos_of_integrable_nonneg_ne_zero (μ := μ(ha)) hc
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun y ↦ mul_self_nonneg _) (x := x) (mul_ne_zero hx hx)
    exact hp.ne' (he a ha f)
  by_contra hb
  obtain ⟨_,ha,hh⟩ := (primitive_negative_integral h₀ b (htr w₀ h₀) hb).exists
  have h := hh μ(ha) (riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _)
    (riemannianVolumeMeasure_isOpenPosMeasure _)
  rw [htr _ ha] at h
  exact h.ne (integral_zero X ℝ)

private theorem trace_bound_of_metric_bound (h₀ : IsKahler w₀) (ha : IsKahler a)
    {C : ℝ} (hC : 0 < C)
    (hp : ∀ t : ℝ, 0 ≤ t → IsKahler (w t))
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
      (w t).val e z ![v,Complex.I • v] ≤ C * w₀.val e z ![v,Complex.I • v]) :
    ∃ A : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖metricTrace ha (w t) x‖ ≤ A := by
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn
    (metricTrace ha w₀).contMDiff.continuous.continuousOn
  refine ⟨(C+1)*D,?_⟩
  intro t ht x
  have hpos : IsKahler ((C+1) • w₀ - w t) := by
    intro e z hz v hv
    change 0 < (C+1) * w₀.val e z ![v,Complex.I • v] - (w t).val e z ![v,Complex.I • v]
    linarith only [hu t ht e z hz v,h₀ e z hz v hv]
  have h := metricTrace_nonneg ha hpos x
  rw [map_sub (metricTrace ha) _ _,map_smul] at h
  change 0 ≤ (C+1) * metricTrace ha w₀ x - metricTrace ha (w t) x at h
  rw [Real.norm_of_nonneg (metricTrace_nonneg ha (hp t ht) x)]
  exact (sub_nonneg.mp h).trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (hD x (mem_univ _))) (add_pos hC one_pos).le)

private theorem identify_tensor_limit (h₀ : IsKahler w₀) {φ : ℝ → FunR} (L : FunR)
    (hform : ∀ t : ℝ, 0 ≤ t →
      w t = Real.exp (-t) • w₀ + (1-Real.exp (-t)) • χ + ddC n X (φ t))
    (hφ : TendstoUniformly (fun t x ↦ φ t x) L atTop)
    (hp : ∀ t : ℝ, 0 ≤ t → IsKahler (w t))
    {C : ℝ} (hC : 0 < C)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
      (w t).val e z ![v,Complex.I • v] ≤ C * w₀.val e z ![v,Complex.I • v])
    {τ : ℕ → ℝ} (ht : Tendsto τ atTop atTop)
    (hb : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Tendsto (fun k ↦ (w (τ k)).val e z) atTop (𝓝 (b.val e z))) :
    b = χ + ddC n X L := by
  apply sub_eq_zero.mp
  apply zero_of_tracePairings h₀
  intro a ha f
  obtain ⟨A,hA⟩ := trace_bound_of_metric_bound h₀ ha hC hp hu
  have h₁ := paired_tendsto (u := fun k x ↦ metricTrace ha (w (τ k)) x)
    ha f (fun k ↦ (metricTrace ha _).contMDiff.continuous)
    (tensor_limit_trace (seq := w ∘ τ) ha hb)
    ⟨A,(ht.eventually (eventually_ge_atTop 0)).mono fun k hk ↦ hA _ hk⟩
  have h₂ := (normalized_trace_integral_tendsto hform L.contMDiff.continuous hφ ha f).comp ht
  have he := tendsto_nhds_unique h₁ h₂
  rw [map_sub (tracePairing ha f) b _,map_add,sub_eq_zero]
  rw [tracePairing_apply,tracePairing_apply,tracePairing_apply,← complexLaplacian_eq_trace,
    integral_mul_complexLaplacian_comm ha f L]
  exact he.trans (congrArg (_ + ·)
    (integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)))

/-- Every pointwise tensor cluster point in the space of smooth closed
real (1,1)-forms of a normalized negative-class flow is automatically
Kähler–Einstein. No convergence of spatial derivatives is required. -/
theorem negative_normalized_tensor_cluster (h₀ : IsKahler w₀)
    (hneg : -firstChernClass w₀ h₀ ∈ kahlerCone n X) (hw : IsNormalizedFlow w₀ w)
    {τ : ℕ → ℝ} (ht : Tendsto τ atTop atTop)
    (hb : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Tendsto (fun k ↦ (w (τ k)).val e z) atTop (𝓝 (b.val e z))) :
    ∃ hp : IsKahler b, ricciForm b hp = -b := by
  obtain ⟨χ,Ω,_,hη,_,hχ,_,hall⟩ := negative_class_potentials h₀ hneg
  obtain ⟨_,C,hC,hsol⟩ := hall w₀ h₀
  obtain ⟨hmet,φ,hi,H,_⟩ := hsol w hw
  have hp : IsKahler b := by
    intro e z hz v hv
    have hev := ((ContinuousAlternatingMap.apply ℝ V ℝ ![v,Complex.I • v]).continuous.tendsto _).comp
      (hb e z hz)
    apply (mul_pos (inv_pos.mpr hC) (h₀ e z hz v hv)).trans_le
    exact ge_of_tendsto hev ((ht.eventually (eventually_ge_atTop 0)).mono
      fun k hk ↦ (hmet _ hk e z hz v).1)
  refine ⟨hp,?_⟩
  obtain ⟨L,_,hφ,_,_⟩ := negative_density_and_mass_tendsto h₀ hη Ω hχ hi H
  have hd := negative_normalized_speed_tendsto h₀ hη Ω hχ hi H
  let u := volumeLogRatio (kahlerVolume b hp) Ω
  have he : L = ⇑u := by
    funext x
    have h₁ := ((hφ.tendsto_at x).add (hd.tendsto_at x)).comp ht
    rw [add_zero] at h₁
    have h₂ := tensor_limit_log (seq := w ∘ τ) hp hb Ω x
    rw [kahlerLog_eq hp Ω] at h₂
    refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with k hk
    have hd' := ((((H _ (add_pos hk one_pos)).2 _ ⟨hk.le,lt_add_one _⟩).2.2 x).hasDerivAt
      (Ico_mem_nhds hk (lt_add_one _))).deriv
    simp only [Function.comp_apply,hd',add_sub_cancel]
  rw [he] at hφ
  have hu := identify_tensor_limit (w := w) (χ := χ) (φ := φ) h₀ u
    (fun t ht ↦ ((H _ (ht.trans_lt (lt_add_one _))).2 t ⟨ht,lt_add_one _⟩).1)
    hφ (fun t ht ↦ ((H _ (ht.trans_lt (lt_add_one _))).2 t ⟨ht,lt_add_one _⟩).2.1)
    hC (fun t ht e z hz v ↦ (hmet t ht e z hz v).2) ht hb
  have hR : ricciVolume Ω - ricciForm b hp = ddC n X u :=
    ricciVolume_sub Ω (kahlerVolume b hp)
  rw [hχ] at hR
  calc
    ricciForm b hp = -(χ + ddC n X u) := by rw [← hR]; abel
    _ = -b := congrArg Neg.neg hu.symm

/-- The same cluster point criterion for the precise rescaling in Theorem 5.2. -/
theorem negative_rescaled_tensor_cluster (h₀ : IsKahler w₀)
    (hneg : -firstChernClass w₀ h₀ ∈ kahlerCone n X) (hw : IsKahlerRicciFlowOn w₀ w ⊤)
    {τ : ℕ → ℝ} (ht : Tendsto τ atTop atTop)
    (hb : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Tendsto (fun k ↦ ((1 / τ k) • w (τ k)).val e z) atTop (𝓝 (b.val e z))) :
    ∃ hp : IsKahler b, ricciForm b hp = -b := by
  have ht' : Tendsto (fun k ↦ Real.log (1+τ k)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 ht)
  refine negative_normalized_tensor_cluster h₀ hneg (normalize_isFlow hw) ht' ?_
  intro e z hz
  have hc : Tendsto (fun k ↦ 1 - (1+τ k)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa using ((tendsto_atTop_add_const_left _ 1 ht).inv_tendsto_atTop.const_sub 1)
  have h := hc.smul (hb e z hz)
  rw [one_smul] at h
  apply h.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with k hk
  have hpos := add_pos one_pos hk
  have hEq : (1 - (1+τ k)⁻¹) • ((1 / τ k) • w (τ k)) =
      normalizeFlow w (Real.log (1+τ k)) := by
    rw [normalizeFlow,Real.exp_neg,Real.exp_log hpos,add_sub_cancel_left,smul_smul]
    congr 1
    field_simp
    ring
  exact congrArg (fun v : ↥(closedForms n X) ↦ v.val e z) hEq

/-- The compactness step of Theorem 5.2 isolated from its geometric conclusion.
Only subsequential convergence to arbitrary smooth closed forms is required.
Neither a positive limit nor a common limit is part of the premise. -/
theorem negative_rescaled_convergence_of_subsequences (h₀ : IsKahler w₀)
    (hneg : -firstChernClass w₀ h₀ ∈ kahlerCone n X) (hw : IsKahlerRicciFlowOn w₀ w ⊤)
    (hc : ∀ τ : ℕ → ℝ, Tendsto τ atTop atTop →
      ∃ (σ : ℕ → ℕ) (b : ↥(closedForms n X)), StrictMono σ ∧
        ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
          TendstoUniformlyOn
            (fun k ↦ iteratedFDeriv ℝ m (((1 / τ (σ k)) • w (τ (σ k))).val e))
            (iteratedFDeriv ℝ m (b.val e)) atTop K) :
    ∃ (b : ↥(closedForms n X)) (hp : IsKahler b), ricciForm b hp = -b ∧
      SmoothLimitOn ⊤ (fun s ↦ (1 / s) • w s) b.val ∧
      ∀ (a : ↥(closedForms n X)) (ha : IsKahler a), ricciForm a ha = -a → a = b := by
  have hlim (τ : ℕ → ℝ) (ht : Tendsto τ atTop atTop) :
      ∃ (σ : ℕ → ℕ) (b : ↥(closedForms n X)) (hp : IsKahler b), ricciForm b hp = -b ∧
        ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
          TendstoUniformlyOn
            (fun k ↦ iteratedFDeriv ℝ m (((1 / τ (σ k)) • w (τ (σ k))).val e))
            (iteratedFDeriv ℝ m (b.val e)) atTop K := by
    obtain ⟨σ,b,hσ,hb⟩ := hc τ ht
    have hpt (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
        Tendsto (fun k ↦ ((1 / τ (σ k)) • w (τ (σ k))).val e z) atTop (𝓝 (b.val e z)) := by
      have h := (hb e 0 {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at
        (mem_singleton z)
      exact ((continuousMultilinearCurryFin0 ℝ V _).continuous.tendsto _).comp h
    obtain ⟨hp,he⟩ := negative_rescaled_tensor_cluster h₀ hneg hw
      (ht.comp hσ.tendsto_atTop) hpt
    exact ⟨σ,b,hp,he,hb⟩
  obtain ⟨_,b,hp,he,_⟩ := hlim _ tendsto_natCast_atTop_atTop
  refine ⟨b,hp,he,?_,fun a ha h ↦ negative_einstein_unique ha hp h he⟩
  intro e
  refine ⟨fun z hz ↦ (b.property.2.1 e z hz.1).1,?_⟩
  intro m K hK hsub
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra h
  rw [not_eventually,frequently_atTop] at h
  choose τ ht hbad using fun k : ℕ ↦ h k
  have ht' := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  obtain ⟨σ,c,hc',hEc,hconv⟩ := hlim τ ht'
  have hh := negative_einstein_unique hc' hp hEc he
  subst c
  obtain ⟨k,hk⟩ := (Metric.tendstoUniformlyOn_iff.mp
    (hconv e m K hK (fun z hz ↦ (hsub hz).1)) ε hε).exists
  exact hbad (σ k) hk

/-- In the original rescaling, all smooth trace tests have a common limit
chosen before the initial metric and the long-time solution. -/
theorem negative_rescaled_weak_trace_limit (h₀ : IsKahler w₀)
    (hneg : -firstChernClass w₀ h₀ ∈ kahlerCone n X) :
    ∃ (χ : ↥(closedForms n X)) (Ω : PositiveVolume n X) (L : X → ℝ),
      IsKahler χ ∧ classOf n X χ = -(2 * Real.pi) • firstChernClass w₀ h₀ ∧
      ricciVolume Ω = -χ ∧ Continuous L ∧
      ∀ (a₀ : ↥(closedForms n X)), IsKahler a₀ →
        ∀ (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn a₀ w ⊤ →
          ∀ (a : ↥(closedForms n X)) (ha : IsKahler a) (f : FunR),
            Tendsto (fun s ↦ ∫ x, f x * metricTrace ha ((1 / s) • w s) x ∂μ(ha)) atTop
              (𝓝 ((∫ x, f x * metricTrace ha χ x ∂μ(ha)) +
                ∫ x, complexLaplacian ha f x * L x ∂μ(ha))) := by
  obtain ⟨χ,Ω,L,hη,hclass,hχ,hL,hsol⟩ := negative_uniform_rescaled h₀ hneg
  refine ⟨χ,Ω,L,hη,hclass,hχ,hL,?_⟩
  intro a₀ ha₀ w hw a ha f
  obtain ⟨φ,hform,hφ⟩ := hsol a₀ ha₀ w hw
  have hφ' : TendstoUniformly (fun t x ↦ φ (Real.exp t) x) L atTop := by
    exact Metric.tendstoUniformly_iff.mpr fun ε hε ↦
      Real.tendsto_exp_atTop.eventually (Metric.tendstoUniformly_iff.mp hφ ε hε)
  let v (t : ℝ) := (Real.exp t)⁻¹ • w (Real.exp t)
  have hv (t : ℝ) (_ht : 0 ≤ t) : v t = Real.exp (-t) • (a₀ + χ) +
      (1 - Real.exp (-t)) • χ + ddC n X (φ (Real.exp t)) := by
    rw [show v t = _ from hform _ (Real.exp_pos _),Real.exp_neg]
    module
  have h := normalized_trace_integral_tendsto (φ := fun t ↦ φ (Real.exp t)) hv hL hφ' ha f
  apply (h.comp Real.tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  simp only [Function.comp_apply,v,Real.exp_log hs,one_div]

end KAWA
