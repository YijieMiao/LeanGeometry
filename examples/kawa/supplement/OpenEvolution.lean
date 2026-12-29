module

public import OpenGeometry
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

/-!
# Calabi estimates on an open manifold

Localized from LeanGeometry's ShiftJets, CalabiUniform, BackgroundCurvature,
TraceEvolution, CalabiControl, CalabiInvariant and CalabiLocal, at 9e547bf.
For KAWA Theorem 3.11, p. 23, all covering constants use a specified compact
subset. The metric and the flow only live on the domain manifold.
-/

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

theorem exists_compact_chart_cover (n : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] {L : Set X} (hL : IsCompact L) :
    ∃ (s : Finset X) (e : X → Chart n X) (K : X → Set (Fin n → ℂ)),
      (∀ x, IsCompact (K x) ∧ K x ⊆ (e x).val.target) ∧
      ∀ y ∈ L, ∃ x ∈ s, y ∈ (e x).val.source ∧ (e x).val y ∈ interior (K x) := by
  let e : X → Chart n X := fun x ↦ ⟨chartAt (Fin n → ℂ) x, chart_mem_atlas _ x⟩
  have hex (x : X) : ∃ K : Set (Fin n → ℂ), (IsCompact K ∧ K ⊆ (e x).val.target) ∧
      (e x).val x ∈ interior K := by
    obtain ⟨K,hK,hx,hu⟩ := exists_compact_subset (e x).val.open_target
      ((e x).val.map_source (mem_chart_source _ _))
    exact ⟨K,⟨hK,hu⟩,hx⟩
  choose K hK hx using hex
  let U := fun x ↦ (e x).val.source ∩ (e x).val ⁻¹' interior (K x)
  have ho (x : X) : IsOpen (U x) := (e x).val.isOpen_inter_preimage isOpen_interior
  have hc : L ⊆ ⋃ x, U x :=
    fun y _ ↦ mem_iUnion.mpr ⟨y,mem_chart_source _ _,hx y⟩
  obtain ⟨s,hs⟩ := hL.elim_finite_subcover U ho hc
  refine ⟨s,e,K,hK,?_⟩
  intro y hyL
  obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (hs hyL)
  exact ⟨x,hx,hy⟩

theorem exists_calabi_evolution_of_comparison {L : Set X} (hL : IsCompact L) (hb : IsKahler b) {N : ℝ} (hN : 0 < N) :
    ∃ A : ℝ, 0 < A ∧ ∀ {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ},
      IsKahlerRicciFlow w₀ w T → t ∈ Ioo 0 T → ∀ (hg : IsKahler (w t)) (x : X), x ∈ L →
      (∀ j : Chart n X, x ∈ j.val.source → ∀ v : V,
        N⁻¹ * b.val j (j.val x) ![v, I • v] ≤ (w t).val j (j.val x) ![v, I • v] ∧
        (w t).val j (j.val x) ![v, I • v] ≤ N * b.val j (j.val x) ![v, I • v]) →
      let S := calabiFunction hb hg
      ∃ Y : ℝ, 0 ≤ Y ∧ gradientNormSq hg S x ≤ 2 * S x * Y ∧
        ∀ j : Chart n X, x ∈ j.val.source →
          deriv (fun s ↦ calabiEnergy b (w s) j (j.val x)) t -
            complexLaplacian hg S x ≤ A * (1 + S x) - Y := by
  obtain ⟨s,e,K,hK,hcov⟩ := exists_compact_chart_cover n X hL
  choose A hA hbound using fun i ↦
    exists_background_contraction_bound hb (e i) (hK i).1 (hK i).2 hN
  have hsum : 0 ≤ ∑ i ∈ s, A i := Finset.sum_nonneg fun i _ ↦ (hA i).le
  refine ⟨(∑ i ∈ s, A i) + 1, by positivity, ?_⟩
  intro w₀ w T t hw ht hg x hxL hc S
  obtain ⟨i,hi,hx,hz⟩ := hcov x hxL
  have hz' := (e i).val.map_source hx
  have hp := metricMatrix_posDef hg (e i) hz'
  obtain ⟨P,_,hP⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp hp.inv.isStrictlyPositive
  rw [star_eq_conjTranspose] at hP
  have hgrad := gradientNormSq_calabiFunction_le hb hg (e i) hz' hP
  have hheat := hw.calabi_heat_le_background ht hb hg (e i) hz' hP
  have hB := hbound i (w t) hg _ (interior_subset hz) (hc (e i) hx)
  rw [← calabiFunction_apply hb hg (e i) hz'] at hB
  rw [(e i).val.left_inv hx] at hgrad hheat hB
  refine ⟨_, calabiDissipation_nonneg hg (e i) hz' P, hgrad, ?_⟩
  intro j hj
  rw [energy_deriv_eq hw ht hb j (e i) hj hx]
  have hA' : A i ≤ ∑ l ∈ s, A l := Finset.single_le_sum (fun l _ ↦ (hA l).le) hi
  have hcomp := hB.trans (mul_le_mul_of_nonneg_right hA'
    (add_nonneg zero_le_one (calabiFunction_nonneg hb hg x)))
  refine hheat.trans (sub_le_sub ?_ le_rfl)
  unfold S
  linarith only [hcomp]

theorem background_curvature_bound {L : Set X} (hL : IsCompact L) (h₀ : IsKahler w₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ L, ∃ (e : Chart n X) (z : Fin n → ℂ),
      z ∈ e.val.target ∧ e.val.symm z = x ∧
      ∀ G : Matrix (Fin n) (Fin n) ℂ, G.PosDef →
        let H := metricMatrix w₀ e z;
        -C * (H⁻¹ * G).trace.re * (G⁻¹ * H).trace.re ≤
          (∑ k, ∑ l, G⁻¹ k l * (H⁻¹ * G * H⁻¹ * loweredCurvature w₀ e z k l).trace).re := by
  classical
  choose B hB using local_curvature_bound h₀
  let U := fun x ↦ { y : X | ∃ (e : Chart n X) (z : Fin n → ℂ), z ∈ e.val.target ∧
    e.val.symm z = y ∧ curvatureCoefficient (metricMatrix w₀ e z) (loweredCurvature w₀ e z) ≤ B x }
  obtain ⟨s, _, hs⟩ := hL.elim_nhds_subcover U (fun x _ ↦ hB x)
  obtain ⟨C, hC⟩ := (s.image B).exists_le
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hxL
  obtain ⟨y, hy, hu⟩ := Set.mem_iUnion₂.mp (hs hxL)
  obtain ⟨e, z, hz, he, h⟩ := hu
  refine ⟨e, z, hz, he, fun G hG ↦ ?_⟩
  exact curvature_contraction_bound (metricMatrix_posDef h₀ e hz) hG _
    (h.trans ((hC _ (Finset.mem_image_of_mem B hy)).trans (le_max_left _ _)))

theorem trace_laplacian_lower {L : Set X} (hL : IsCompact L) (h₀ : IsKahler w₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ L, ∃ (e : Chart n X) (z : V),
      z ∈ e.val.target ∧ e.val.symm z = x ∧
      ∀ (b : ↥(closedForms n X)) (hb : IsKahler b),
        (traceTensorSquare (metricMatrix w₀ e z) (metricMatrix b e z)
          (relativeMetricDerivative w₀ b e z)).re - metricTrace h₀ (ricciForm b hb) x -
            C * metricTrace h₀ b x * metricTrace hb w₀ x ≤
              complexLaplacian hb (metricTrace h₀ b) x := by
  obtain ⟨C,hC,H⟩ := background_curvature_bound hL h₀
  refine ⟨C,hC,fun x hxL ↦ ?_⟩
  obtain ⟨e,z,hz,rfl,h⟩ := H x hxL
  refine ⟨e,z,hz,rfl,?_⟩
  intro b hb
  have hB := h _ (metricMatrix_posDef hb e hz)
  dsimp only at hB
  rw [← metricTrace_apply h₀ b e hz, ← metricTrace_apply hb w₀ e hz,
    Complex.ofReal_re, Complex.ofReal_re] at hB
  have he := congrArg Complex.re (relative_trace_laplacian h₀ hb e hz)
  simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re] at he
  linarith only [he,hB]

theorem trace_heat_calabi_of_comparison {L : Set X} (hL : IsCompact L) (hb : IsKahler b) {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ L, ∃ (e : Chart n X) (z : V),
      z ∈ e.val.target ∧ e.val.symm z = x ∧
      ∀ (w₀ : ↥(closedForms n X)) (T : ℝ) (w : ℝ → ↥(closedForms n X))
        (hw : IsKahlerRicciFlow w₀ w T) (t : ℝ) (ht : t ∈ Ico 0 T),
        (∀ v : V, N⁻¹ * b.val e z ![v, I • v] ≤ (w t).val e z ![v, I • v] ∧
          (w t).val e z ![v, I • v] ≤ N * b.val e z ![v, I • v]) →
        derivWithin (fun s ↦ metricTrace hb (w s) x) (Ico 0 T) t -
          complexLaplacian (hw.2.2.choose t ht) (metricTrace hb (w t)) x +
          calabiEnergy b (w t) e z / (N * (n : ℝ) + 1) ≤ C := by
  obtain ⟨C,hC,H⟩ := trace_laplacian_lower hL hb
  have hD : 0 ≤ N * (n : ℝ) := mul_nonneg hN.le (Nat.cast_nonneg _)
  refine ⟨C * (N * n) * (N * n), mul_nonneg (mul_nonneg hC hD) hD, fun x hxL ↦ ?_⟩
  obtain ⟨e,z,hz,rfl,h⟩ := H x hxL
  refine ⟨e,z,hz,rfl,?_⟩
  intro w₀ T w hw t ht hbound
  have hp := hw.2.2.choose t ht
  have hf := metricTrace_le_of_form_le hb e hz (fun v ↦ (hbound v).2)
  have hr := metricTrace_le_of_form_le hp e hz
    (fun v ↦ (inv_mul_le_iff₀ hN).mp (hbound v).1)
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hf hC) hr
    (metricTrace_nonneg hp hb _) (mul_nonneg hC hD)
  have hs := (Complex.nonneg_iff.mp (traceTensorSquare_nonneg (metricMatrix_posDef hb e hz)
    (metricMatrix_posDef hp e hz) (relativeMetricDerivative b (w t) e z))).1
  have he := (calabiEnergy_le_trace hb hp e hz).trans
    (mul_le_mul_of_nonneg_right (hr.trans (le_add_of_nonneg_right zero_le_one)) hs)
  rw [mul_comm] at he
  have hdiv := div_le_of_le_mul₀ (add_nonneg hD zero_le_one) hs he
  rw [trace_time_reference hw hb ht hp e hz]
  linarith only [h _ hp, hprod, hdiv]

theorem trace_heat_calabiFunction_on {U : Set X} (hU : IsCompact U) (hb : IsKahler b) {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w₀ : ↥(closedForms n X)) (T : ℝ)
      (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
      (∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
        ∀ v : V, N⁻¹ * b.val e z ![v, I • v] ≤ (w t).val e z ![v, I • v] ∧
          (w t).val e z ![v, I • v] ≤ N * b.val e z ![v, I • v]) →
      ∀ t (ht : t ∈ Ico 0 T), ∀ x ∈ U,
        let hp := hw.2.2.choose t ht
        derivWithin (fun s ↦ metricTrace hb (w s) x) (Ico 0 T) t -
          complexLaplacian hp (metricTrace hb (w t)) x +
          calabiFunction hb hp x / (N * (n : ℝ) + 1) ≤ C := by
  obtain ⟨C,hC,H⟩ := trace_heat_calabi_of_comparison hU hb hN
  refine ⟨C,hC,?_⟩
  intro w₀ T w hw hcomp t ht x hx hp
  obtain ⟨e,z,hz,rfl,h⟩ := H x hx
  rw [calabiFunction_apply hb hp e hz]
  exact h w₀ T w hw t ht (hcomp t ht e z hz hx)

theorem calabi_cutoff_bound (hb : IsKahler b) {K : Set X} (hK : IsCompact K)
    {N A : ℝ} (hN : 0 < N) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w₀ : ↥(closedForms n X)) (T : ℝ)
      (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
      (∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ K →
        ∀ v : V, N⁻¹ * b.val e z ![v, Complex.I • v] ≤ (w t).val e z ![v, Complex.I • v] ∧
          (w t).val e z ![v, Complex.I • v] ≤ N * b.val e z ![v, Complex.I • v]) →
      ∀ u : ℝ → FunR, ContinuousOn (fun p : X × ℝ ↦ u p.2 p.1) (K ×ˢ Ico 0 T) →
      (∀ t (ht : t ∈ Ico 0 T), ∀ x ∈ K,
        u t x ∈ Icc 0 (calabiFunction hb (hw.2.2.choose t ht) x)) →
      (∀ t ∈ Ico 0 T, ∀ x ∈ K, x ∉ interior K → u t x = 0) →
      (∀ t (ht : t ∈ Ioo 0 T), ∀ x ∈ interior K,
        let hg := hw.2.2.choose t ⟨ht.1.le,ht.2⟩
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧
        deriv (fun s ↦ u s x) t - complexLaplacian hg (u t) x ≤
          A * (1 + calabiFunction hb hg x)) →
      (∀ t ∈ Ico 0 T, ∀ x ∈ K, t / (1 + t) * u t x ≤ C) ∧
      (∀ M : ℝ, 0 ≤ M → (∀ x ∈ K, u 0 x ≤ M) →
        ∀ t ∈ Ico 0 T, ∀ x ∈ K, u t x ≤ M + C) := by
  obtain ⟨B,hB,htrace⟩ := trace_heat_calabiFunction_on hK hb hN
  let L := N * n + 1
  have hL : 0 < L := by unfold L; positivity
  let D := (A + 2) * L
  have hD : 0 < D := by unfold D; positivity
  let P := A + D * B
  have hP : 0 ≤ P := by unfold P; positivity
  let C := P + D * (N * n)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro w₀ T w hw hc u hcont hu hfront hheat
  have hmain (f : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
      (hf : ContinuousOn f (Ico 0 T)) (hf' : ∀ t ∈ Ico 0 T, f t ∈ Icc (0 : ℝ) 1)
      (hd : ∀ t ∈ Ioo 0 T, ∃ d ≤ (1 : ℝ), HasDerivAt f d t)
      (hi : ∀ x ∈ K, f 0 * u 0 x ≤ M) :
      ∀ t ∈ Ico 0 T, ∀ x ∈ K, f t * u t x ≤ M + C := by
    intro t ht x hx
    let Q : X × ℝ → ℝ := fun p ↦ f p.2 * u p.2 p.1 + D * metricTrace hb (w p.2) p.1
    have ht' : t ∈ Icc (0 : ℝ) t := ⟨ht.1,le_rfl⟩
    have hs : Icc 0 t ⊆ Ico 0 T := fun _ hr ↦ ⟨hr.1,hr.2.trans_lt ht.2⟩
    have hq : ContinuousOn Q (K ×ˢ Ico 0 T) :=
      ((hf.comp (s := K ×ˢ Ico 0 T) continuousOn_snd (fun _ h ↦ h.2)).mul hcont).add
        (continuousOn_const.mul ((SmoothMetricFamily.continuousOn_metricTrace hw.1 hb).mono
          (prod_mono_left (subset_univ K))))
    obtain ⟨⟨y,s⟩,hy,hm⟩ := (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := t))).exists_isMaxOn
      ⟨(x,t),hx,ht'⟩ (hq.mono (prod_mono_right hs))
    have hy' : y ∈ K := hy.1
    have hst : s ∈ Icc (0 : ℝ) t := hy.2
    have hst' := hs hst
    have hg := hw.2.2.choose s hst'
    have htx := metricTrace_nonneg hb (hw.2.2.choose t ht) x
    have hxt : f t * u t x ≤ Q (x,t) :=
      le_add_of_nonneg_right (mul_nonneg hD.le htx)
    apply (hxt.trans (hm (show (x,t) ∈ K ×ˢ Icc 0 t from ⟨hx,ht'⟩))).trans
    have htr : metricTrace hb (w s) y ≤ N * n := by
      let e : Chart n X := ⟨chartAt V y, chart_mem_atlas _ _⟩
      have he : y ∈ e.val.source := mem_chart_source _ _
      have hz := e.val.map_source he
      have hky : e.val.symm (e.val y) ∈ K := by rwa [e.val.left_inv he]
      simpa only [e.val.left_inv he] using
        (metricTrace_le_of_form_le hb e hz (g := w s) (N := N)
          (fun v ↦ (hc s hst' e _ hz hky v).2))
    suffices hfu : f s * u s y ≤ M + P by
      change f s * u s y + D * metricTrace hb (w s) y ≤ M + (P + D * (N * n))
      rw [← add_assoc]
      exact add_le_add hfu (mul_le_mul_of_nonneg_left htr hD.le)
    rcases hst.1.eq_or_lt with h0|hpos
    · subst s
      exact (hi y hy').trans (le_add_of_nonneg_right hP)
    by_cases hiy : y ∈ interior K
    · have hop : s ∈ Ioo (0 : ℝ) T := ⟨hpos,hst'.2⟩
      have hmax : IsLocalMax (⇑(f s • u s + D • metricTrace hb (w s))) y := by
        filter_upwards [mem_interior_iff_mem_nhds.mp hiy] with z hz
        exact hm (show (z,s) ∈ K ×ˢ Icc 0 t from ⟨hz,hst⟩)
      have hlap := (complexLaplacian_maximum hg _ hmax).2
      rw [map_add, map_smul, map_smul] at hlap
      change f s * complexLaplacian hg (u s) y +
        D * complexLaplacian hg (metricTrace hb (w s)) y ≤ 0 at hlap
      obtain ⟨d,hd',hdf⟩ := hd s hop
      obtain ⟨hdiff,huheat⟩ := hheat s hop y hiy
      have hdt := (trace_time_diff hb hw hst' y).hasDerivWithinAt
      have hdt' := hdt.hasDerivAt (Ico_mem_nhds hpos hst'.2)
      have hder := ((hdf.fun_mul hdiff.hasDerivAt).fun_add (hdt'.const_mul D)).hasDerivWithinAt (s := Iio s)
      have hp := left_deriv_nonneg_at_max hpos hder (fun r hr ↦
        hm (show (y,r) ∈ K ×ˢ Icc 0 t from ⟨hy',hr.1,hr.2.trans hst.2⟩))
      have htHeat := htrace w₀ T w hw hc s hst' y hy'
      exact (absorb (hf' s hst') hd' (hu s hst' y hy') hA hL
        (hlap.trans hp) huheat htHeat).trans (le_add_of_nonneg_left hM)
    · rw [hfront s hst' y hy' hiy, mul_zero]
      exact add_nonneg hM hP
  constructor
  · have hp (t : ℝ) (ht : t ∈ Ico (0 : ℝ) T) : 0 < 1 + t := add_pos_of_pos_of_nonneg one_pos ht.1
    have ht : ContinuousOn (fun t : ℝ ↦ t / (1 + t)) (Ico 0 T) :=
      continuousOn_id.div (continuousOn_const.add continuousOn_id) (fun t h ↦ (hp t h).ne')
    have hf (t : ℝ) (h : t ∈ Ico (0 : ℝ) T) : t / (1+t) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg h.1 (hp t h).le,(div_le_iff₀ (hp t h)).mpr (by simp)⟩
    have hd (t : ℝ) (h : t ∈ Ioo (0 : ℝ) T) :
        ∃ d ≤ (1 : ℝ), HasDerivAt (fun s ↦ s / (1 + s)) d t := by
      have h' := hp t ⟨h.1.le,h.2⟩
      refine ⟨_, ?_, (hasDerivAt_id' t).fun_div ((hasDerivAt_id' t).const_add 1) h'.ne'⟩
      rw [div_le_iff₀ (sq_pos_of_pos h')]
      nlinarith [h.1]
    simpa only [zero_add] using hmain _ 0 le_rfl ht hf hd (by simp)
  · intro M hM hi
    simpa only [one_mul] using hmain (fun _ ↦ 1) M hM continuousOn_const
      (fun _ _ ↦ ⟨zero_le_one,le_rfl⟩)
      (fun t _ ↦ ⟨0,zero_le_one,hasDerivAt_const t 1⟩) (by simpa using hi)

end KAWA.OpenDomain
