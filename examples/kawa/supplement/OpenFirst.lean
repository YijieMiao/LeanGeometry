module

public import OpenCutoff
import all LeanGeometry.Geometry.Kahler.BackgroundCurvature
import all LeanGeometry.KahlerRicciFlow.CalabiCutoff
import all LeanGeometry.KahlerRicciFlow.CalabiLocal
import all LeanGeometry.KahlerRicciFlow.CalabiIntrinsic
import all LeanGeometry.KahlerRicciFlow.InitialJets
import all LeanGeometry.KahlerRicciFlow.FlowClass
import LeanGeometry.KahlerRicciFlow.ShiftJets
import LeanGeometry.Geometry.Kahler.MetricTracePositive
import LeanGeometry.Geometry.Kahler.MetricOrder
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace KAWA.OpenDomain
open Matrix Complex Set Filter
open scoped Manifold ContDiff ENNReal Topology ComplexOrder MatrixOrder Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
  {b g w₀ : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

/-! Adapted from LeanGeometry's CalabiIntrinsic, 9e547bf. -/

variable [SigmaCompactSpace X]
theorem calabiFunction_bound_of_comparison (hb : IsKahler b)
    {U K : Set X} (hu : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (T : ℝ) (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
      (∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
        ∀ v : V, N⁻¹ * b.val e z ![v, I • v] ≤ (w t).val e z ![v, I • v] ∧
          (w t).val e z ![v, I • v] ≤ N * b.val e z ![v, I • v]) →
      ∀ t (ht : t ∈ Ico 0 T), ∀ x ∈ K,
        let S := calabiFunction hb (hw.2.2.choose t ht)
        t / (1 + t) * S x ≤ C ∧ S x ≤ C₀ := by
  classical
  obtain ⟨L,f,hL,hLU,hKL,hf,hzero,hone⟩ := intrinsic_cutoff (n := n) hu hk hku
  obtain ⟨A,hA,hev⟩ := exists_calabi_evolution_of_comparison hL hb hN
  obtain ⟨B,hB,hbound⟩ := cutoff_control hL hb f hN
  obtain ⟨C,hC,H⟩ := calabi_cutoff_bound hb hL hN (A := A + 8 * B) (by positivity)
  refine ⟨C,hC,?_⟩
  intro w₀ h₀
  obtain ⟨M,hM⟩ := hL.exists_bound_of_continuousOn
    (calabiFunction hb h₀).contMDiff.continuous.continuousOn
  refine ⟨|M| + C,?_⟩
  intro T w hw hc
  let S := fun t ↦ if ht : t ∈ Ico 0 T then calabiFunction hb (hw.2.2.choose t ht) else 0
  have hS (t : ℝ) (ht : t ∈ Ico 0 T) : S t = calabiFunction hb (hw.2.2.choose t ht) :=
    dite_eq_left ht
  let u := fun t ↦ f * f * S t
  have hu' (t : ℝ) (x : X) : u t x = f x * f x * S t x := rfl
  have hcont : ContinuousOn (fun p : X × ℝ ↦ S p.2 p.1) (univ ×ˢ Ico 0 T) := by
    apply glue_continuity (n := n)
    intro e
    apply (SmoothMetricFamily.locallySmooth_calabiEnergy hw.1 hw.2.2.choose hb e).continuousOn.congr
    intro p hp
    change S p.1 (e.val.symm p.2) = calabiEnergy b (w p.1) e p.2
    rw [hS p.1 hp.1, calabiFunction_apply hb _ e hp.2]
  have hf' : Continuous (fun p : X × ℝ ↦ f p.1) :=
    f.contMDiff.continuous.comp continuous_fst
  have hsub (t : ℝ) (ht : t ∈ Ico 0 T) (x : X) :
      u t x ∈ Icc 0 (calabiFunction hb (hw.2.2.choose t ht) x) := by
    rw [hu',hS t ht]
    have hn := calabiFunction_nonneg hb (hw.2.2.choose t ht) x
    exact ⟨mul_nonneg (mul_self_nonneg _) hn, mul_le_of_le_one_left hn
      ((mul_le_of_le_one_right (hf x).1 (hf x).2).trans (hf x).2)⟩
  have hfront (t : ℝ) (x : X) (hx : x ∉ interior L) : u t x = 0 := by
    rw [hu',hzero x hx,zero_mul,zero_mul]
  have hheat (t : ℝ) (ht : t ∈ Ioo 0 T) (x : X) (hx : x ∈ interior L) :
      let hg := hw.2.2.choose t ⟨ht.1.le,ht.2⟩
      DifferentiableAt ℝ (fun s ↦ u s x) t ∧
        deriv (fun s ↦ u s x) t - complexLaplacian hg (u t) x ≤
          (A + 8 * B) * (1 + calabiFunction hb hg x) := by
    intro hg
    have hxU := hLU (interior_subset hx)
    let j : Chart n X := ⟨chartAt V x, chart_mem_atlas _ _⟩
    have hxj : x ∈ j.val.source := mem_chart_source _ _
    have hz := j.val.map_source hxj
    have ht' : t ∈ Ico (0 : ℝ) T := ⟨ht.1.le,ht.2⟩
    have hcmp (e : Chart n X) (hy : x ∈ e.val.source) :=
      hc t ht' e _ (e.val.map_source hy) ((e.val.left_inv hy).symm ▸ hxU)
    obtain ⟨hl,hn⟩ := hbound _ hg x (interior_subset hx) hcmp (hf x)
    obtain ⟨Y,hY,hkato,he⟩ := hev hw ht hg x (interior_subset hx) hcmp
    have htN := Ico_mem_nhds ht.1 ht.2
    have hd := ((timeSmooth (SmoothMetricFamily.locallySmooth_calabiEnergy hw.1 hw.2.2.choose hb j) hz).differentiableOn
      (by simp) t ht').differentiableAt htN
    have heq : (fun s ↦ u s x) =ᶠ[𝓝 t] fun s ↦
        f x * f x * calabiEnergy b (w s) j (j.val x) := by
      filter_upwards [htN] with s hs
      rw [hu',hS s hs]
      rfl
    have hdu := (hd.hasDerivAt.const_mul (f x * f x)).congr_of_eventuallyEq heq
    refine ⟨hdu.differentiableAt, ?_⟩
    rw [hdu.deriv,show u t = f * f * calabiFunction hb hg by unfold u; rw [hS t ht']]
    exact cutoff_heat hg f _ x hA.le hB (hf x) (calabiFunction_nonneg hb hg x) hl hn
      (hkato.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left zero_le_one) zero_le_two) hY)) (he j hxj)
  obtain ⟨hpos,hall⟩ := H w₀ T w hw (fun t ht e z hz hx ↦ hc t ht e z hz (hLU hx)) u
    ((hf'.mul hf').continuousOn.mul (hcont.mono (prod_mono_left (subset_univ L))))
    (fun t ht x _ ↦ hsub t ht x) (fun t _ x _ ↦ hfront t x) hheat
  intro t ht x hx
  have ht0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl,ht.1.trans_lt ht.2⟩
  have hi (y : X) (hy : y ∈ L) : u 0 y ≤ |M| := by
    have he : calabiFunction hb (hw.2.2.choose 0 ht0) y = calabiFunction hb h₀ y := by
      let e : Chart n X := ⟨chartAt V y, chart_mem_atlas _ _⟩
      change calabiEnergy b (w 0) e (e.val y) = calabiEnergy b w₀ e (e.val y)
      rw [hw.2.1]
    exact (hsub 0 ht0 y).2.trans (he.trans_le
      ((le_abs_self _).trans ((hM y hy).trans (le_abs_self M))))
  have h := And.intro (hpos t ht x (hKL hx)) (hall _ (abs_nonneg M) hi t ht x (hKL hx))
  rwa [hu',hone x hx,one_mul,one_mul,hS t ht] at h

theorem backgroundFirstNorm_bound_of_comparison (hb : IsKahler b)
    {U K : Set X} (hu : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (e : Chart n X) z, z ∈ e.val.target →
        e.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val e z ![v, I • v] ≤ (w t).val e z ![v, I • v] ∧
          (w t).val e z ![v, I • v] ≤ N * b.val e z ![v, I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x ∈ K,
        backgroundFirstNorm b (w t) x ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → backgroundFirstNorm b (w t) x ≤ C ε) := by
  obtain ⟨B,_,H⟩ := calabiFunction_bound_of_comparison hb hu hk hku hN
  let F := fun M : ℝ ↦ N * n + Real.sqrt (2 * (M * (N * n) ^ 3))
  refine ⟨fun ε ↦ F (B / (ε / (1 + ε))),?_⟩
  intro a ha
  obtain ⟨M,hM⟩ := H a ha
  refine ⟨F M,?_⟩
  intro τ w hw hc t ht ht' x hx
  obtain ⟨T,htT,hT⟩ := KAWA.IsKahlerRicciFlowOn.finite_interval ht ht'
  have hlt {s : ℝ} (h : s ∈ Ico 0 T) : ENNReal.ofReal s < τ :=
    (ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt htT.2)).mpr h.2 |>.trans_le hT
  have hf := hw T (ht.trans_lt htT.2) hT
  have hg := hf.2.2.choose t htT
  have htr : metricTrace hb (w t) x ≤ N * n := by
    let e : Chart n X := ⟨chartAt V x, chart_mem_atlas _ _⟩
    have hx' : x ∈ e.val.source := mem_chart_source _ _
    have hz := e.val.map_source hx'
    have hy : e.val.symm (e.val x) ∈ U := by rw [e.val.left_inv hx']; exact hku hx
    have h := metricTrace_le_of_form_le hb e hz (N := N) (g := w t)
      (fun v ↦ (hc t ht ht' e _ hz hy v).2)
    rwa [e.val.left_inv hx'] at h
  obtain ⟨hp,ha'⟩ := hM T w hf (fun s h ↦ hc s h.1 (hlt h)) t htT x hx
  refine ⟨backgroundFirstNorm_le_of_bounds hb hg x htr ha', fun ε hε he ↦
    backgroundFirstNorm_le_of_bounds hb hg x htr (M := B / (ε / (1 + ε))) ?_⟩
  rw [le_div_iff₀ (by positivity), mul_comm]
  have hmono : ε / (1 + ε) ≤ t / (1 + t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [he]
  exact (mul_le_mul_of_nonneg_right hmono (calabiFunction_nonneg hb hg x)).trans hp

end KAWA.OpenDomain
