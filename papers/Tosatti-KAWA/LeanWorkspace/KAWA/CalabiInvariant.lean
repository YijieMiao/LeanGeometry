module

public import LeanWorkspace.KAWA.CalabiControl
public import LeanWorkspace.KAWA.ChartJacobian
import all LeanWorkspace.KAWA.CurvatureChange
import all LeanWorkspace.KAWA.CurvatureContinuity
import LeanWorkspace.KAWA.TimePrimitive
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic.Ring

/-!
# The global Calabi energy for KAWA Theorem 3.11

The difference of two Chern connections transforms tensorially. Taking
its squared norm with respect to the moving metric gives a smooth real
function, independent of the choice of holomorphic coordinates.
-/

public section
namespace KAWA
open Matrix Complex Filter Set IsManifold
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g b : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- The inhomogeneous derivatives of the holomorphic frame change cancel. -/
theorem chernSymbol_difference_change (hb : IsKahler b) (hg : IsKahler g) (e f : Chart n X)
    (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) (k : Fin n) :
    let F := f.val ∘ e.val.symm
    let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
    J * (chernSymbol g e z k - chernSymbol b e z k) =
      (∑ a, J a k • (chernSymbol g f (F z) a - chernSymbol b f (F z) a)) * J := by
  intro F J
  have h₁ := change_symbol hg e f hz hx k
  have h₂ := change_symbol hb e f hz hx k
  simp only [jac, F, J] at h₁ h₂ ⊢
  rw [Matrix.mul_sub, h₁, h₂, add_sub_add_right_eq_sub]
  simp only [smul_sub, Finset.sum_sub_distrib, Matrix.sub_mul]

private theorem trace_change_frame (J G Y : Mat) (hJ : IsUnit J.det) :
    ((Jᴴ * G * J)⁻¹ * (Jᴴ * Y * J)).trace = (G⁻¹ * Y).trace := by
  have hJ' : IsUnit Jᴴ.det := by rw [det_conjTranspose]; exact hJ.star
  simp only [Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul_cancel_left Jᴴ _ hJ', ← Matrix.mul_assoc _ _ J,
    ← Matrix.mul_assoc, trace_mul_cycle, J.mul_nonsing_inv hJ, Matrix.one_mul]

private noncomputable def calabiGram (G : Mat) (D : Fin n → Mat) : Mat :=
  Matrix.of fun l k ↦ (G⁻¹ * ((D l)ᴴ * G * D k)).trace

private theorem calabiGram_change {J G : Mat} {D E : Fin n → Mat} (hJ : IsUnit J.det)
    (h : ∀ k, J * E k = (∑ a, J a k • D a) * J) :
    calabiGram (Jᴴ * G * J) E = Jᴴ * calabiGram G D * J := by
  let Y := fun k ↦ ∑ a, J a k • D a
  have he (l k) : (E l)ᴴ * (Jᴴ * G * J) * E k = Jᴴ * ((Y l)ᴴ * G * Y k) * J := by
    calc
      _ = (J * E l)ᴴ * G * (J * E k) := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [h l, h k, conjTranspose_mul]
        simp only [Y, Matrix.mul_assoc]
  refine Matrix.ext fun l k ↦ ?_
  rw [calabiGram, of_apply, he, trace_change_frame _ _ _ hJ,
    Matrix.mul_assoc Jᴴ, Matrix.mul_apply]
  unfold Y
  rw [conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.mul_sum, trace_sum, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [calabiGram, of_apply, conjTranspose_smul, conjTranspose_apply,
    Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
  ring

private theorem calabiEnergy_gram (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) :
    let G := metricMatrix g e z
    let D := fun k ↦ chernSymbol g e z k - chernSymbol b e z k
    calabiEnergy b g e z = (G⁻¹ * calabiGram G D).trace.re := by
  intro G D
  rw [calabiEnergy_connection hg e hz]
  rfl

/-- The three contractions defining the Calabi energy are independent of
the chart, including the change of frame on the derivative index. -/
theorem calabiEnergy_change (hb : IsKahler b) (hg : IsKahler g) (e f : Chart n X)
    (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) :
    calabiEnergy b g e z = calabiEnergy b g f (f.val (e.val.symm z)) := by
  let J := LinearMap.toMatrix' (fderiv ℂ (f.val ∘ e.val.symm) z).toLinearMap
  have hJ : IsUnit J.det := isUnit_iff_ne_zero.mpr (chartJac_ne_zero e f hz hx)
  have h := calabiGram_change (G := metricMatrix g f (f.val (e.val.symm z)))
    (D := fun a ↦ chernSymbol g f (f.val (e.val.symm z)) a - chernSymbol b f (f.val (e.val.symm z)) a)
    (E := fun k ↦ chernSymbol g e z k - chernSymbol b e z k)
    hJ (chernSymbol_difference_change hb hg e f hz hx)
  rw [calabiEnergy_gram hg e hz, calabiEnergy_gram hg f (f.val.map_source hx)]
  rw [metricMatrix_change g e f hz hx, h, trace_change_frame _ _ _ hJ]

private theorem calabi_contraction_smooth {G : ℝ × V → Mat} {A : ℝ × V → Fin n → Mat}
    {p : ℝ × V} (hg : ContDiffAt ℝ ∞ (fun y ↦ (G y)⁻¹) p)
    (ha : ∀ k, ContDiffAt ℝ ∞ (fun y ↦ A y k) p) :
    ContDiffAt ℝ ∞ (fun y ↦ (traceTensorSquare (G y) (G y) (A y)).re) p := by
  have hi (i j : Fin n) : ContDiffAt ℝ ∞ (fun y ↦ (G y)⁻¹ i j) p :=
    contDiffAt_pi.mp (contDiffAt_pi.mp hg i) j
  have hd (k i j : Fin n) : ContDiffAt ℝ ∞ (fun y ↦ A y k i j) p :=
    contDiffAt_pi.mp (contDiffAt_pi.mp (ha k) i) j
  have hs : ContDiffAt ℝ ∞ (fun y ↦ traceTensorSquare (G y) (G y) (A y)) p := by
    simp only [traceTensorSquare_indices]
    refine ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun l _ ↦ ContDiffAt.sum fun i _ ↦
      ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun q _ ↦ ContDiffAt.sum fun r _ ↦ ?_
    exact ((((hi i j).mul (hi k l)).mul (hi r q)).mul (hd k q i)).mul
      ((starL ℝ).toContinuousLinearMap.contDiff.contDiffAt.comp p (hd l r j))
  exact Complex.reCLM.contDiff.contDiffAt.comp p hs

/-- The scalar energy has local smooth extensions in space and time, even at
the initial time. The family need not satisfy an evolution equation. -/
theorem SmoothMetricFamily.locallySmooth_calabiEnergy
    {w : ℝ → ↥(closedForms n X)} {T : ℝ} (hw : SmoothMetricFamily w T)
    (hp : ∀ t ∈ Ico 0 T, IsKahler (w t)) (hb : IsKahler b) (e : Chart n X) :
    LocallySmoothOnProduct (Ico 0 T) e.val.target (fun t ↦ calabiEnergy b (w t) e) := by
  intro t z ht hz
  obtain ⟨G,hG,he⟩ := hw e t z ht hz
  obtain ⟨D,hD,hd⟩ := ((hw e).fderiv_space e.val.open_target) t z ht hz
  have hi : IsUnit (G (t,z)).det := by
    rw [← he.eq_of_nhdsWithin ⟨ht,hz⟩]
    exact isUnit_iff_ne_zero.mpr (metricMatrix_posDef (hp t ht) e hz).det_pos.ne'
  let A : ℝ × V → Fin n → Mat := fun p k ↦
    (2 : ℂ)⁻¹ • (D p (Pi.single k 1) - I • D p (I • Pi.single k 1)) -
      G p * chernSymbol b e p.2 k
  have hA (k : Fin n) : ContDiffAt ℝ ∞ (fun p ↦ A p k) (t,z) := by
    let v : V := Pi.single k 1
    have hB := metricMatrix_smooth b e hz
    have hiB := isUnit_iff_ne_zero.mpr (metricMatrix_posDef hb e hz).det_pos.ne'
    have hB' := hB.fderiv_right (m := ∞) (by simp)
    have hc : ContDiffAt ℝ ∞ (fun p : ℝ × V ↦ chernSymbol b e p.2 k) (t,z) :=
      matrix_product_smooth ((inverse_smooth hiB).comp (t,z)
          (hB.comp (f := Prod.snd) (t,z) contDiffAt_snd))
        ((((hB'.clm_apply (contDiffAt_const (c := v))).sub
          ((hB'.clm_apply (contDiffAt_const (c := I • v))).const_smul I)).const_smul
            (2 : ℂ)⁻¹).comp (f := Prod.snd) (t,z) contDiffAt_snd)
    exact (((hD.clm_apply (contDiffAt_const (c := v))).sub
      ((hD.clm_apply (contDiffAt_const (c := I • v))).const_smul I)).const_smul
        (2 : ℂ)⁻¹).sub (matrix_product_smooth hG hc)
  refine ⟨_, calabi_contraction_smooth (G := G) (A := A) ((inverse_smooth hi).comp (t,z) hG) hA, ?_⟩
  filter_upwards [he,hd] with p hp' hd'
  unfold calabiEnergy
  have ha : relativeMetricDerivative b (w p.1) e p.2 = A p := by
    funext k
    unfold relativeMetricDerivative wirtinger
    erw [hp', hd']
  rw [ha, hp']

/-- Smoothness on the open coordinate domain of each pair of metrics. -/
theorem calabiEnergy_smooth (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) : ContDiffAt ℝ ∞ (calabiEnergy b g e) z := by
  have hw : SmoothMetricFamily (fun _ ↦ g) 1 := by
    intro f t y _ hy
    exact ⟨fun p ↦ metricMatrix g f p.2,
      (metricMatrix_smooth g f hy).comp (f := Prod.snd) (t,y) contDiffAt_snd, Filter.EventuallyEq.rfl⟩
  have hs := hw.locallySmooth_calabiEnergy (fun _ _ ↦ hg) hb e
  exact e.val.open_target.contDiffOn_iff.mp (hs.contDiffOn_slice e.val.open_target
    (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, zero_lt_one⟩)) hz

private theorem calabi_preferred_eq (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) {x : X} (hx : x ∈ e.val.source) :
    let f : Chart n X := ⟨chartAt V x, chart_mem_atlas _ x⟩
    calabiEnergy b g f (f.val x) = calabiEnergy b g e (e.val x) := by
  intro f
  have hf : x ∈ f.val.source := mem_chart_source _ _
  have h := calabiEnergy_change hb hg f e (f.val.map_source hf)
    (show f.val.symm (f.val x) ∈ e.val.source by rwa [f.val.left_inv hf])
  rwa [f.val.left_inv hf] at h

/-- The global smooth function |∇ᵇg|² measured with g. -/
@[expose] noncomputable def calabiFunction (hb : IsKahler b) (hg : IsKahler g) : FunR where
  val x :=
    let e : Chart n X := ⟨chartAt V x, chart_mem_atlas _ x⟩
    calabiEnergy b g e (e.val x)
  property := by
    let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
    intro x
    let e : Chart n X := ⟨chartAt V x, chart_mem_atlas _ x⟩
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have he := subset_maximalAtlas (I := 𝓘(ℝ, V)) (n := ∞) e.property
    have hd := contMDiffAt_iff_contDiffAt.mpr (calabiEnergy_smooth hb hg e (e.val.map_source hx))
    apply (hd.comp x (contMDiffAt_of_mem_maximalAtlas he hx)).congr_of_eventuallyEq
    exact (e.val.open_source.eventually_mem hx).mono fun _ hy ↦ calabi_preferred_eq hb hg e hy

theorem calabiFunction_apply (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target) :
    calabiFunction hb hg (e.val.symm z) = calabiEnergy b g e z := by
  have h := calabi_preferred_eq hb hg e (e.val.map_target hz)
  rwa [e.val.right_inv hz] at h

theorem calabiFunction_nonneg (hb : IsKahler b) (hg : IsKahler g) (x : X) :
    0 ≤ calabiFunction hb hg x := by
  let e : Chart n X := ⟨chartAt V x, chart_mem_atlas _ x⟩
  exact calabiEnergy_nonneg hg e (e.val.map_source (show x ∈ e.val.source from mem_chart_source _ _))

/-- Joint continuity on the actual space-time domain. No values are assigned
to the global function outside the interval where the metrics are positive. -/
theorem SmoothMetricFamily.continuous_calabiFunction
    {w : ℝ → ↥(closedForms n X)} {T : ℝ} (hw : SmoothMetricFamily w T)
    (hp : ∀ t ∈ Ico 0 T, IsKahler (w t)) (hb : IsKahler b) :
    Continuous (fun p : X × ↥(Ico 0 T) ↦ calabiFunction hb (hp p.2 p.2.property) p.1) := by
  let R : X × ℝ → ℝ := fun p ↦
    let e : Chart n X := ⟨chartAt V p.1, chart_mem_atlas _ p.1⟩
    calabiEnergy b (w p.2) e (e.val p.1)
  have hR : ContinuousOn R (univ ×ˢ Ico 0 T) := by
    apply glue_continuity (n := n)
    intro e
    apply (hw.locallySmooth_calabiEnergy hp hb e).continuousOn.congr
    intro p h
    have he := calabiFunction_apply hb (hp p.1 h.1) e h.2
    exact he
  let j : X × ↥(Ico 0 T) → X × ℝ := fun p ↦ (p.1, p.2.val)
  have hj : Continuous j := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have he : (fun p : X × ↥(Ico 0 T) ↦ calabiFunction hb (hp p.2 p.2.property) p.1) = R ∘ j := rfl
  rw [he]
  exact hR.comp_continuous hj fun p ↦ ⟨mem_univ _, p.2.property⟩

/-- The trace heat inequality on any set where (3.27) holds for a global
flow. The reference metric and the comparison factor alone determine the
constants. The quantity appearing with positive sign is the same global
smooth function in each chart. -/
theorem trace_heat_calabiFunction_on (hb : IsKahler b) {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set X) (w₀ : ↥(closedForms n X)) (T : ℝ)
      (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
      (∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
        ∀ v : V, N⁻¹ * b.val e z ![v, I • v] ≤ (w t).val e z ![v, I • v] ∧
          (w t).val e z ![v, I • v] ≤ N * b.val e z ![v, I • v]) →
      ∀ t (ht : t ∈ Ico 0 T), ∀ x ∈ U,
        let hp := hw.2.2.choose t ht
        derivWithin (fun s ↦ metricTrace hb (w s) x) (Ico 0 T) t -
          complexLaplacian hp (metricTrace hb (w t)) x +
          calabiFunction hb hp x / (N * (n : ℝ) + 1) ≤ C := by
  obtain ⟨C,hC,H⟩ := trace_heat_calabi_of_comparison hb hN
  refine ⟨C,hC,?_⟩
  intro U w₀ T w hw hcomp t ht x hx hp
  obtain ⟨e,z,hz,rfl,h⟩ := H x
  rw [calabiFunction_apply hb hp e hz]
  exact h w₀ T w hw t ht (hcomp t ht e z hz hx)

end KAWA
