module

public import LeanWorkspace.KAWA.ScalarLogFlow
public import LeanWorkspace.KAWA.FlowJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import all LeanWorkspace.KAWA.SmoothFamily
import all LeanWorkspace.KAWA.ScalarEvolution
import LeanWorkspace.KAWA.PotentialBound

/-!
# Compatible initial time derivatives for KAWA §3.3, page 15

At step j we add a spatially smooth coefficient times a cutoff of
t^(j+1)/(j+1)!. Near zero the new metric is a convex combination of the
old metric and its polynomial perturbation. The Faà di Bruno formula
shows that derivatives of the log determinant through order j are
unchanged. Commuting right time derivatives with spatial derivatives
gives agreement across all approximation orders and time intervals.
-/

public section
namespace KAWA
open Filter Set
open scoped Manifold ContDiff Topology ComplexOrder Matrix.Norms.Elementwise

section Time
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set ℝ} {U : Set E} {f : ℝ → E → F}

omit [NormedSpace ℝ E] in
private theorem alongTime {t : ℝ} {z : E} (hz : z ∈ U) :
    Tendsto (fun r ↦ (r,z)) (𝓝[s] t) (𝓝[s ×ˢ U] (t,z)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact (continuous_id.prodMk continuous_const).continuousAt.continuousWithinAt
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ⟨hr,hz⟩

private theorem timeSmooth (hf : LocallySmoothOnProduct s U f) {z : E} (hz : z ∈ U) :
    ContDiffOn ℝ ∞ (fun t ↦ f t z) s := by
  intro t ht
  obtain ⟨G,hG,he⟩ := hf t z ht hz
  exact (hG.comp t (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt.congr_of_eventuallyEq
    ((alongTime hz).eventually he) (he.eq_of_nhdsWithin ⟨ht,hz⟩)

/-- Taking a one-sided time derivative preserves the local smooth extensions. -/
theorem LocallySmoothOnProduct.derivWithin_time (hf : LocallySmoothOnProduct s U f)
    (hs : UniqueDiffOn ℝ s) : LocallySmoothOnProduct s U
      (fun t y ↦ derivWithin (fun r ↦ f r y) s t) := by
  intro t z ht hz
  obtain ⟨G,hG,he⟩ := hf t z ht hz
  refine ⟨fun p ↦ fderiv ℝ G p (1,0),
    (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const, ?_⟩
  have hd := (hG.of_le (m := 1) (by simp)).eventually (by simp)
  filter_upwards [self_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr he,
    hd.filter_mono nhdsWithin_le_nhds] with p hp he' hd'
  have hh := (hd'.differentiableAt_one.hasFDerivAt.comp p.1
    (hasFDerivAt_prodMk_left p.1 p.2)).hasDerivAt
  exact (hh.hasDerivWithinAt.congr_of_eventuallyEq_of_mem
    ((alongTime hp.2).eventually he') hp.1).derivWithin (hs _ hp.1)

/-- Joint smoothness for time derivatives of arbitrary order at boundary times. -/
theorem LocallySmoothOnProduct.iteratedDerivWithin_time (hf : LocallySmoothOnProduct s U f)
    (hs : UniqueDiffOn ℝ s) (j : ℕ) : LocallySmoothOnProduct s U
      (fun t y ↦ iteratedDerivWithin j (fun r ↦ f r y) s t) := by
  induction j with
  | zero => simpa only [iteratedDerivWithin_zero]
  | succ j ih =>
    simp only [iteratedDerivWithin_succ]
    exact ih.derivWithin_time hs

private theorem comp_jet {s' : Set ℝ} {a b : ℝ → E} {g : E → F} {k : ℕ}
    (hs : UniqueDiffOn ℝ s) (hx : 0 ∈ s) (hs' : UniqueDiffOn ℝ s') (hx' : 0 ∈ s')
    (ha : ContDiffWithinAt ℝ ∞ a s 0) (hb : ContDiffWithinAt ℝ ∞ b s' 0)
    (hg : ContDiffAt ℝ ∞ g (a 0))
    (he : ∀ j ≤ k, iteratedDerivWithin j a s 0 = iteratedDerivWithin j b s' 0) :
    iteratedDerivWithin k (g ∘ a) s 0 = iteratedDerivWithin k (g ∘ b) s' 0 := by
  have h0 : a 0 = b 0 := by simpa only [iteratedDerivWithin_zero] using he 0 (Nat.zero_le k)
  have hg' : ContDiffAt ℝ ∞ g (b 0) := h0 ▸ hg
  rw [iteratedDerivWithin_vcomp_eq_sum_orderedFinpartition hg.contDiffWithinAt ha
    uniqueDiffOn_univ hs hx (mapsTo_univ _ _) (by simp),
    iteratedDerivWithin_vcomp_eq_sum_orderedFinpartition hg'.contDiffWithinAt hb
    uniqueDiffOn_univ hs' hx' (mapsTo_univ _ _) (by simp), h0]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact congrArg _ (funext fun i ↦ he _ (c.partSize_le i))

omit [NormedSpace ℝ E] in
private theorem alongSpace {t : ℝ} {z : E} (ht : t ∈ s) (hU : IsOpen U) (hz : z ∈ U) :
    Tendsto (fun y ↦ (t,y)) (𝓝 z) (𝓝[s ×ˢ U] (t,z)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact (continuous_const.prodMk continuous_id).continuousAt
  · exact (hU.eventually_mem hz).mono fun _ hy ↦ ⟨ht,hy⟩

private theorem derivWithin_fderiv (hf : LocallySmoothOnProduct s U f)
    (hs : UniqueDiffOn ℝ s) (hU : IsOpen U) {t : ℝ} {z : E} (ht : t ∈ s) (hz : z ∈ U) :
    derivWithin (fun r ↦ fderiv ℝ (f r) z) s t =
      fderiv ℝ (fun y ↦ derivWithin (fun r ↦ f r y) s t) z := by
  obtain ⟨G,hG,he⟩ := hf t z ht hz
  have he' := eventually_eventually_nhdsWithin.mpr he
  have he₁ : (fun r ↦ fderiv ℝ (f r) z) =ᶠ[𝓝[s] t]
      (fun r ↦ fderiv ℝ (fun y ↦ G (r,y)) z) := by
    filter_upwards [(alongTime hz).eventually he', self_mem_nhdsWithin] with r hr hr'
    exact (show f r =ᶠ[𝓝 z] (fun y ↦ G (r,y)) from
      (alongSpace hr' hU hz).eventually hr).fderiv_eq
  rw [he₁.derivWithin_eq_of_mem ht]
  apply HasDerivWithinAt.derivWithin _ (hs _ ht)
  apply HasDerivAt.hasDerivWithinAt
  apply hasDerivAt_fderiv_space (f := fun r y ↦ G (r,y)) (hG.of_le (by simp))
  have hi : Tendsto (fun y ↦ (t,y)) (𝓝 z) (𝓝 (t,z)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hd := (hG.of_le (m := 1) (by simp)).eventually (by simp)
  filter_upwards [(alongSpace ht hU hz).eventually he', hi.eventually hd,
    hU.eventually_mem hz] with y hy hy' hyU
  have hh := (hy'.differentiableAt_one.hasFDerivAt.comp t
    (hasFDerivAt_prodMk_left t y)).hasDerivAt
  have he₂ : (fun r ↦ f r y) =ᶠ[𝓝[s] t] (fun r ↦ G (r,y)) :=
    (alongTime hyU).eventually hy
  erw [he₂.derivWithin_eq_of_mem ht, hh.hasDerivWithinAt.derivWithin (hs _ ht)]
  exact hh

/-- On a half-open cylinder this also covers iterated right derivatives at zero. -/
theorem LocallySmoothOnProduct.iteratedDerivWithin_fderiv_space
    (hf : LocallySmoothOnProduct s U f) (hs : UniqueDiffOn ℝ s) (hU : IsOpen U)
    {t : ℝ} {z : E} (ht : t ∈ s) (hz : z ∈ U) (j : ℕ) :
    iteratedDerivWithin j (fun r ↦ fderiv ℝ (f r) z) s t =
      fderiv ℝ (fun y ↦ iteratedDerivWithin j (fun r ↦ f r y) s t) z := by
  induction j generalizing t with
  | zero => simp only [iteratedDerivWithin_zero]
  | succ j ih =>
    simp only [iteratedDerivWithin_succ]
    refine Eq.trans ?_ (derivWithin_fderiv (hf.iteratedDerivWithin_time hs j) hs hU ht hz)
    exact (show iteratedDerivWithin j (fun r ↦ fderiv ℝ (f r) z) s =ᶠ[𝓝[s] t]
      (fun r ↦ fderiv ℝ (fun y ↦ iteratedDerivWithin j (fun q ↦ f q y) s r) z) from
      eventually_mem_nhdsWithin.mono fun r hr ↦ ih hr).derivWithin_eq_of_mem ht

end Time

local notation "V(" m ")" => (Fin m → ℂ)
local notation "Mat(" m ")" => Matrix (Fin m) (Fin m) ℂ
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
variable {T : ℝ} {w v : ℝ → ↥(closedForms n X)} {w₀ χ : ↥(closedForms n X)}
variable [IsManifold 𝓘(ℂ, V(n)) ω X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- Each time jet of a scalar family is a global smooth function. -/
theorem SmoothScalarFamily.contMDiff_timeJet {f : X × ℝ → ℝ}
    (hf : SmoothScalarFamily (n := n) f T) {t : ℝ} (ht : t ∈ Ico 0 T) (j : ℕ) :
    ContMDiff 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞
      (fun x ↦ iteratedDerivWithin j (fun r ↦ f (x,r)) (Ico 0 T) t) := by
  have h : SmoothScalarFamily (n := n)
      (fun p : X × ℝ ↦ iteratedDerivWithin j (fun r ↦ f (p.1,r)) (Ico 0 T) p.2) T :=
    fun e ↦ (hf e).iteratedDerivWithin_time (uniqueDiffOn_Ico _ _) j
  exact h.contMDiff_slice ht

private theorem smooth_correction {φ : ℝ → FunR}
    (hf : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T)
    (a : FunR) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) :
    SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ (φ p.2 + b p.2 • a) p.1) T := by
  intro e t z ht hz
  obtain ⟨G,hG,he⟩ := hf e t z ht hz
  have ha : ContDiffAt ℝ ∞ ((⇑a ∘ e.val.symm) ∘ Prod.snd) (t,z) :=
    (smooth_in_chart a e hz).comp (t,z) contDiffAt_snd
  refine ⟨fun p ↦ G p + b p.1 * a (e.val.symm p.2),
    hG.add ((hb.contDiffAt.comp (t,z) contDiffAt_fst).mul
      ha), ?_⟩
  filter_upwards [he] with p hp
  exact congrArg (· + b p.1 * a (e.val.symm p.2)) hp

variable [T2Space X] [CompactSpace X]

private theorem log_jet {S : ℝ} (hT : 0 < T) (hS : 0 < S) (Ω : PositiveVolume n X)
    (hw : SmoothMetricFamily w T) (hv : SmoothMetricFamily v S)
    (hp : ∀ t ∈ Ico 0 T, IsKahler (w t))
    {k : ℕ} (he : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j ≤ k,
      iteratedDerivWithin j (fun t ↦ metricMatrix (w t) e z) (Ico 0 T) 0 =
        iteratedDerivWithin j (fun t ↦ metricMatrix (v t) e z) (Ico 0 S) 0)
    (x : X) :
    iteratedDerivWithin k (fun t ↦ kahlerLog (w t) Ω x) (Ico 0 T) 0 =
      iteratedDerivWithin k (fun t ↦ kahlerLog (v t) Ω x) (Ico 0 S) 0 := by
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have ht : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  let g : Mat(n) → ℝ := fun m ↦ Real.log ((n.factorial : ℝ) * m.det.re / Ω.density e (e.val x))
  have hg : ContDiffAt ℝ ∞ g (metricMatrix (w 0) e (e.val x)) :=
    ((contDiffAt_const.mul (smooth_det_re (G := id) contDiffAt_id)).div_const _).log
      (div_pos (mul_pos (factorial_pos_real n) (metricMatrix_det_pos (hp _ ht) e hz))
        (Ω.positive e _ hz)).ne'
  have ha := comp_jet (uniqueDiffOn_Ico _ _) ht (uniqueDiffOn_Ico 0 S) ⟨le_rfl,hS⟩
    (timeSmooth (hw e) hz _ ht) (timeSmooth (hv e) hz _ ⟨le_rfl,hS⟩) hg (he e _ hz)
  exact ha

section Cutoff

private noncomputable abbrev metricTopology : TopologicalSpace ↥(closedForms n X) :=
  moduleTopology ℝ ↥(closedForms n X)
attribute [local instance] metricTopology
omit [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ, V(n)) ω X] in
private theorem metricAdd : ContinuousAdd ↥(closedForms n X) :=
  ModuleTopology.continuousAdd ℝ ↥(closedForms n X)
omit [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ, V(n)) ω X] in
private theorem metricSMul : ContinuousSMul ℝ ↥(closedForms n X) :=
  ModuleTopology.continuousSMul ℝ ↥(closedForms n X)

attribute [local instance] metricAdd metricSMul

private theorem cutoff_perturb (hT : 0 < T) (hc : Continuous w)
    (hp : ∀ t ∈ Ico 0 T, IsKahler (w t)) (a : ↥(closedForms n X)) (k : ℕ) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ b 0 = 0 ∧
      (∀ t ∈ Ico 0 T, IsKahler (w t + b t • a)) ∧
      (∀ j ≤ k, iteratedDerivWithin j b (Ico 0 T) 0 = 0) ∧
      iteratedDerivWithin (k+1) b (Ico 0 T) 0 = 1 := by
  let c : ℝ := ((k+1).factorial : ℝ)⁻¹
  let p := fun t : ℝ ↦ t ^ (k+1) * c
  have h0 : p 0 = 0 := by simp [p]
  have hd : ContDiff ℝ ∞ p := (contDiff_id.pow _).mul contDiff_const
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), IsKahler (w t + p t • a) :=
    ((hc.add (hd.continuous.smul continuous_const)).tendsto 0).eventually
      ((isOpen_IsKahler n X).eventually_mem (by
        change IsKahler (w 0 + p 0 • a)
        rw [h0, zero_smul, add_zero]
        exact hp _ ⟨le_rfl,hT⟩))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp hnear
  let u : ContDiffBump (0 : ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let b := fun t ↦ u t * p t
  have he : b =ᶠ[𝓝 (0 : ℝ)] p := by
    filter_upwards [u.eventuallyEq_one] with t ht
    exact (congrArg (· * p t) ht).trans (one_mul _)
  have ht : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have hj (i : ℕ) : iteratedDerivWithin i b (Ico 0 T) 0 =
      (↑((k+1).descFactorial i) * (0 : ℝ) ^ (k+1-i)) * c := by
    rw [(he.filter_mono nhdsWithin_le_nhds).iteratedDerivWithin_eq he.eq_of_nhds]
    exact (iteratedDerivWithin_mul_const_field (fun t : ℝ ↦ t^(k+1)) c).trans
      (congrArg (· * c) (iteratedDerivWithin_pow ht (uniqueDiffOn_Ico _ _) _ _))
  refine ⟨b,u.contDiff.mul hd,he.eq_of_nhds.trans h0,?_,?_,?_⟩
  · intro t h
    by_cases htr : dist t 0 < r
    · have hh := (hr' htr).convex (hp t h) (u.nonneg (x := t)) u.le_one
      rwa [smul_add, smul_smul, add_right_comm, ← add_smul, add_sub_cancel, one_smul] at hh
    · have hu : u t = 0 := u.zero_of_le_dist (le_of_not_gt htr)
      simpa only [b, hu,zero_mul,zero_smul,add_zero] using hp t h
  · intro j hjk
    rw [hj, zero_pow (Nat.sub_ne_zero_of_lt (Nat.lt_succ_of_le hjk)), mul_zero, zero_mul]
  · rw [hj, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
    exact mul_inv_cancel₀ (factorial_pos_real _).ne'

omit [T2Space X] [CompactSpace X] in
private theorem corrected_metric (w₀ χ : ↥(closedForms n X)) (φ : ℝ → FunR)
    (b : ℝ → ℝ) (a : FunR) (t : ℝ) :
    w₀ + t • χ + ddC n X (φ t + b t • a) =
      (w₀ + t • χ + ddC n X (φ t)) + b t • ddC n X a := by
  rw [map_add, map_smul, ← add_assoc]

omit [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ, V(n)) ω X] in
private theorem metric_perturb_jet (hT : 0 < T) (hw : SmoothMetricFamily w T)
    (a : ↥(closedForms n X)) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (e : Chart n X) (z : V(n)) (hz : z ∈ e.val.target) {j : ℕ}
    (hj : iteratedDerivWithin j b (Ico 0 T) 0 = 0) :
    iteratedDerivWithin j (fun t ↦ metricMatrix (w t + b t • a) e z) (Ico 0 T) 0 =
      iteratedDerivWithin j (fun t ↦ metricMatrix (w t) e z) (Ico 0 T) 0 := by
  have ht : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  simp only [metricMatrix_add,metricMatrix_smul]
  have hd : ContDiffWithinAt ℝ j b (Ico 0 T) 0 := hb.contDiffWithinAt.of_le (by simp)
  rw [iteratedDerivWithin_fun_add (g := fun t ↦ b t • metricMatrix a e z) ht (uniqueDiffOn_Ico _ _)
    ((timeSmooth (hw e) hz _ ht).of_le (by simp)) (hd.smul contDiffWithinAt_const),
    iteratedDerivWithin_smul_const ht (uniqueDiffOn_Ico _ _) hd, hj, zero_smul, add_zero]

private theorem construct_jets (hT : 0 < T)
    (hb : ∀ t ∈ Ico 0 T, IsKahler (w₀ + t • χ)) (Ω : PositiveVolume n X) (k : ℕ) :
    ∃ φ : ℝ → FunR, SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
      φ 0 = 0 ∧ Continuous (fun t ↦ w₀ + t • χ + ddC n X (φ t)) ∧
      (∀ t ∈ Ico 0 T, IsKahler (w₀ + t • χ + ddC n X (φ t))) ∧
      ∀ x : X, ∀ j < k, iteratedDerivWithin (j+1) (fun s ↦ φ s x) (Ico 0 T) 0 =
        iteratedDerivWithin j (fun t ↦ kahlerLog (w₀ + t • χ + ddC n X (φ t)) Ω x)
          (Ico 0 T) 0 := by
  have ht : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  induction k with
  | zero =>
    refine ⟨fun _ ↦ 0, ?_, rfl, ?_, ?_, fun _ j hj ↦ (Nat.not_lt_zero j hj).elim⟩
    · intro e t z _ _
      exact ⟨fun _ ↦ 0, contDiffAt_const, Eventually.of_forall fun _ ↦ rfl⟩
    · simp only [map_zero, add_zero]
      exact continuous_const.add (continuous_id.smul continuous_const)
    · simpa only [map_zero, add_zero] using hb
  | succ k ih =>
    obtain ⟨φ,hφ,h0,hc,hp,hj⟩ := ih
    let w := fun t ↦ w₀ + t • χ + ddC n X (φ t)
    have hw : SmoothMetricFamily w T := smoothMetricFamily_of_potential w₀ χ hφ
    have hlog : SmoothScalarFamily (n := n)
        (fun p : X × ℝ ↦ kahlerLog (w p.2) Ω p.1) T :=
      hw.locallySmooth_kahlerLog hp Ω
    let a : FunR := ⟨fun x ↦
      iteratedDerivWithin k (fun t ↦ kahlerLog (w t) Ω x) (Ico 0 T) 0 -
      iteratedDerivWithin (k+1) (fun t ↦ φ t x) (Ico 0 T) 0,
      (hlog.contMDiff_timeJet ht k).sub (hφ.contMDiff_timeJet ht (k+1))⟩
    obtain ⟨b,hb',hb0,hp',hj',hk'⟩ := cutoff_perturb hT hc hp (ddC n X a) k
    let ψ := fun t ↦ φ t + b t • a
    let v := fun t ↦ w₀ + t • χ + ddC n X (ψ t)
    have he (t : ℝ) : v t = w t + b t • ddC n X a := corrected_metric _ _ _ _ _ _
    have hψ : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) T :=
      smooth_correction hφ a hb'
    have hv : SmoothMetricFamily v T := smoothMetricFamily_of_potential w₀ χ hψ
    refine ⟨ψ,hψ,?_,?_,?_,?_⟩
    · simp only [ψ,h0,hb0,zero_smul,add_zero]
    · change Continuous v
      rw [funext he]
      exact hc.add (hb'.continuous.smul continuous_const)
    · intro t h
      change IsKahler (v t)
      rw [he]
      exact hp' _ h
    intro x j h
    have hjk := Nat.le_of_lt_succ h
    have hlogeq := log_jet hT hT Ω hw hv hp (k := j) (by
      intro e z hz i hi
      simp only [he]
      exact (metric_perturb_jet hT hw _ hb' e z hz (hj' _ (hi.trans hjk))).symm) x
    change iteratedDerivWithin (j+1) (fun s ↦ φ s x + b s * a x) (Ico 0 T) 0 =
      iteratedDerivWithin j (fun t ↦ kahlerLog (v t) Ω x) (Ico 0 T) 0
    rw [← hlogeq, iteratedDerivWithin_fun_add ht (uniqueDiffOn_Ico _ _)
      ((hφ.contDiffOn_time x 0 ht).of_le (by simp))
      ((hb'.contDiffWithinAt.of_le (by simp)).mul contDiffWithinAt_const),
      iteratedDerivWithin_mul_const_field]
    rcases hjk.eq_or_lt with rfl | hjk
    · rw [hk', one_mul]
      exact add_sub_cancel _ _
    · rw [hj' _ hjk, zero_mul, add_zero]
      exact hj x j hjk

end Cutoff

private theorem residual_jet (hT : 0 < T)
    (Ω : PositiveVolume n X) (k : ℕ) {φ : ℝ → FunR}
    (hφ : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T)
    (hp : ∀ t ∈ Ico 0 T, IsKahler (w₀ + t • χ + ddC n X (φ t)))
    (hj : ∀ x : X, ∀ j < k+1, iteratedDerivWithin (j+1) (fun t ↦ φ t x) (Ico 0 T) 0 =
      iteratedDerivWithin j (fun t ↦ kahlerLog (w₀ + t • χ + ddC n X (φ t)) Ω x) (Ico 0 T) 0) :
    ∀ x : X, ∀ j ≤ k, iteratedDerivWithin j (fun t ↦
      derivWithin (fun s ↦ φ s x) (Ico 0 T) t -
        kahlerLog (w₀ + t • χ + ddC n X (φ t)) Ω x) (Ico 0 T) 0 = 0 := by
  intro x j h
  let w := fun t ↦ w₀ + t • χ + ddC n X (φ t)
  have hw : SmoothMetricFamily w T := smoothMetricFamily_of_potential w₀ χ hφ
  have hlog : SmoothScalarFamily (n := n)
      (fun p : X × ℝ ↦ kahlerLog (w p.2) Ω p.1) T :=
    hw.locallySmooth_kahlerLog hp Ω
  have ht : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have hd := (hφ.contDiffOn_time x).derivWithin (m := ∞) (uniqueDiffOn_Ico _ _) (by simp)
  refine (iteratedDerivWithin_sub (n := j) ht (uniqueDiffOn_Ico _ _)
    ((hd 0 ht).of_le (by simp)) ((hlog.contDiffOn_time x 0 ht).of_le (by simp))).trans ?_
  rw [← iteratedDerivWithin_succ']
  exact sub_eq_zero.mpr (hj x j (Nat.lt_succ_of_le h))

/-- Given the positive affine background of §3.3, there is a jointly smooth
trial potential in the positive locus whose parabolic residual has vanishing
time derivatives through any prescribed order. No solution is used. -/
theorem exists_smooth_potential_residual_jet (hT : 0 < T)
    (hb : ∀ t ∈ Ico 0 T, IsKahler (w₀ + t • χ)) (Ω : PositiveVolume n X) (k : ℕ) :
    ∃ φ : ℝ → FunR, SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
      φ 0 = 0 ∧ (∀ t ∈ Ico 0 T, IsKahler (w₀ + t • χ + ddC n X (φ t))) ∧
      ∀ x : X, ∀ j ≤ k, iteratedDerivWithin j (fun t ↦
        derivWithin (fun s ↦ φ s x) (Ico 0 T) t -
          kahlerLog (w₀ + t • χ + ddC n X (φ t)) Ω x) (Ico 0 T) 0 = 0 := by
  obtain ⟨φ,hφ,h0,_,hp,hj⟩ := construct_jets hT hb Ω (k+1)
  exact ⟨φ,hφ,h0,hp,residual_jet hT Ω k hφ hp hj⟩

private theorem derivative_set_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : ℝ} (hT : 0 < T) (hS : 0 < S) (f : ℝ → F) (k : ℕ) :
    iteratedDerivWithin k f (Ico 0 T) 0 = iteratedDerivWithin k f (Ico 0 S) 0 := by
  have h : Ico (0 : ℝ) T =ᶠ[𝓝 0] Ico (0 : ℝ) S := by
    filter_upwards [gt_mem_nhds hT,gt_mem_nhds hS] with t ht hs
    exact ⟨fun ha ↦ ⟨ha.1,hs⟩,fun ha ↦ ⟨ha.1,ht⟩⟩
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_congr_set h]

omit [T2Space X] [CompactSpace X] in
private theorem metric_jet_of_potential {S : ℝ} (hT : 0 < T) (hS : 0 < S)
    (w₀ χ : ↥(closedForms n X)) {φ ψ : ℝ → FunR}
    (hf : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T)
    (hg : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) S)
    {j : ℕ} (he : ∀ i ≤ j, ∀ x, iteratedDerivWithin i (fun t ↦ φ t x) (Ico 0 T) 0 =
      iteratedDerivWithin i (fun t ↦ ψ t x) (Ico 0 S) 0)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) :
    iteratedDerivWithin j (fun t ↦ metricMatrix (w₀ + t • χ + ddC n X (φ t)) e z) (Ico 0 T) 0 =
      iteratedDerivWithin j (fun t ↦ metricMatrix (w₀ + t • χ + ddC n X (ψ t)) e z)
        (Ico 0 S) 0 := by
  let A := fun t : ℝ ↦ metricMatrix (w₀ + t • χ) e z
  let B := fun (u : ℝ → FunR) (t : ℝ) ↦ fderiv ℝ (fderiv ℝ (⇑(u t) ∘ e.val.symm)) z
  have ht : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have hs : (0 : ℝ) ∈ Ico 0 S := ⟨le_rfl,hS⟩
  have hu := e.val.open_target
  have hd := (hf e).fderiv_space hu
  have hd' := (hg e).fderiv_space hu
  have ha : ContDiffWithinAt ℝ ∞ (B φ) (Ico 0 T) 0 :=
    timeSmooth (hd.fderiv_space hu) hz _ ht
  have hb : ContDiffWithinAt ℝ ∞ (B ψ) (Ico 0 S) 0 :=
    timeSmooth (hd'.fderiv_space hu) hz _ hs
  have hc : ∀ i ≤ j, iteratedDerivWithin i (B φ) (Ico 0 T) 0 =
      iteratedDerivWithin i (B ψ) (Ico 0 S) 0 := by
    intro i hi
    refine (hd.iteratedDerivWithin_fderiv_space (uniqueDiffOn_Ico _ _) hu ht hz i).trans
      (Eq.trans ?_ (hd'.iteratedDerivWithin_fderiv_space (uniqueDiffOn_Ico _ _) hu hs hz i).symm)
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hu.eventually_mem hz] with y hy
    refine ((hf e).iteratedDerivWithin_fderiv_space (uniqueDiffOn_Ico _ _) hu ht hy i).trans
      (Eq.trans ?_ ((hg e).iteratedDerivWithin_fderiv_space (uniqueDiffOn_Ico _ _) hu hs hy i).symm)
    exact congrArg (fun f ↦ fderiv ℝ f y) (funext fun r ↦ he i hi (e.val.symm r))
  have hf' : ContDiffWithinAt ℝ j A (Ico 0 T) 0 :=
    (timeSmooth (smoothMetricFamily_affine w₀ χ T e) hz _ ht).of_le (by simp)
  have hg' : ContDiffWithinAt ℝ j A (Ico 0 S) 0 :=
    (timeSmooth (smoothMetricFamily_affine w₀ χ S e) hz _ hs).of_le (by simp)
  have hj := comp_jet (uniqueDiffOn_Ico _ _) ht (uniqueDiffOn_Ico _ _) hs ha hb
    (leviCLM n).contDiff.contDiffAt hc
  have h1 : ContDiffWithinAt ℝ j ((leviCLM n) ∘ B φ) (Ico 0 T) 0 :=
    ((leviCLM n).contDiff.contDiffAt.comp_contDiffWithinAt 0 ha).of_le (by simp)
  have h2 : ContDiffWithinAt ℝ j ((leviCLM n) ∘ B ψ) (Ico 0 S) 0 :=
    ((leviCLM n).contDiff.contDiffAt.comp_contDiffWithinAt 0 hb).of_le (by simp)
  simp only [metricMatrix_add _ (ddC n X _), metricMatrix_ddC _ _ hz]
  exact (iteratedDerivWithin_fun_add ht (uniqueDiffOn_Ico _ _) hf' h1).trans
    ((congrArg₂ (· + ·) (derivative_set_eq hT hS A j) hj).trans
      (iteratedDerivWithin_fun_add hs (uniqueDiffOn_Ico _ _) hg' h2).symm)

private theorem compare_jets {S : ℝ} (hT : 0 < T) (hS : 0 < S)
    (Ω : PositiveVolume n X) {φ ψ : ℝ → FunR}
    (hf : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T)
    (hg : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) S)
    (h0 : φ 0 = ψ 0) (hp : ∀ t ∈ Ico 0 T, IsKahler (w₀ + t • χ + ddC n X (φ t)))
    {k : ℕ}
    (hu : ∀ x : X, ∀ j < k, iteratedDerivWithin (j+1) (fun t ↦ φ t x) (Ico 0 T) 0 =
      iteratedDerivWithin j (fun t ↦ kahlerLog (w₀ + t • χ + ddC n X (φ t)) Ω x) (Ico 0 T) 0)
    (hv : ∀ x : X, ∀ j < k, iteratedDerivWithin (j+1) (fun t ↦ ψ t x) (Ico 0 S) 0 =
      iteratedDerivWithin j (fun t ↦ kahlerLog (w₀ + t • χ + ddC n X (ψ t)) Ω x) (Ico 0 S) 0)
    (x : X) :
    iteratedDerivWithin k (fun t ↦ φ t x) (Ico 0 T) 0 =
      iteratedDerivWithin k (fun t ↦ ψ t x) (Ico 0 S) 0 := by
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    cases k with
    | zero => simp only [iteratedDerivWithin_zero, h0]
    | succ j =>
      rw [hu x j (Nat.lt_succ_self _), hv x j (Nat.lt_succ_self _)]
      apply log_jet hT hS Ω (smoothMetricFamily_of_potential w₀ χ hf)
        (smoothMetricFamily_of_potential w₀ χ hg) hp _ x
      intro e z hz i hi
      refine metric_jet_of_potential hT hS w₀ χ hf hg ?_ e hz
      intro l hl y
      have hlj := Nat.lt_succ_of_le (hl.trans hi)
      exact ih l hlj (fun a r hr ↦ hu a r (hr.trans hlj))
        (fun a r hr ↦ hv a r (hr.trans hlj)) y

private theorem first_jet (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) {φ : ℝ → FunR}
    (h0 : φ 0 = 0) (x : X)
    (hu : iteratedDerivWithin 1 (fun t ↦ φ t x) (Ico 0 T) 0 =
      iteratedDerivWithin 0 (fun t ↦ kahlerLog (w₀ + t • χ + ddC n X (φ t)) Ω x) (Ico 0 T) 0) :
    iteratedDerivWithin 1 (fun t ↦ φ t x) (Ico 0 T) 0 =
      volumeLogRatio (kahlerVolume w₀ h₀) Ω x := by
  rw [hu,iteratedDerivWithin_zero,h0,map_zero,zero_smul,add_zero,add_zero,kahlerLog_eq h₀ Ω]

private theorem second_jet (hT : 0 < T) (h₀ : IsKahler w₀) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) {φ : ℝ → FunR}
    (hf : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T)
    (h0 : φ 0 = 0) (hp : ∀ t ∈ Ico 0 T, IsKahler (w₀ + t • χ + ddC n X (φ t)))
    (hu : ∀ x : X, ∀ j < 2, iteratedDerivWithin (j+1) (fun t ↦ φ t x) (Ico 0 T) 0 =
      iteratedDerivWithin j (fun t ↦ kahlerLog (w₀ + t • χ + ddC n X (φ t)) Ω x) (Ico 0 T) 0)
    (x : X) :
    iteratedDerivWithin 2 (fun t ↦ φ t x) (Ico 0 T) 0 = -scalarCurvature w₀ h₀ x := by
  let a := volumeLogRatio (kahlerVolume w₀ h₀) Ω
  let ψ := fun t : ℝ ↦ t • a
  have ht : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have hg : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) T := by
    have h : SmoothScalarFamily (n := n)
        (fun p : X × ℝ ↦ (0 : FunR) p.1) T :=
      fun _ _ _ _ _ ↦ ⟨fun _ ↦ 0,contDiffAt_const,Eventually.of_forall fun _ ↦ rfl⟩
    simpa only [id_eq,zero_add,ψ] using
      smooth_correction (φ := fun _ ↦ 0) h a (contDiff_id (𝕜 := ℝ))
  have he : ∀ i ≤ 1, ∀ y, iteratedDerivWithin i (fun t ↦ φ t y) (Ico 0 T) 0 =
      iteratedDerivWithin i (fun t ↦ ψ t y) (Ico 0 T) 0 := by
    intro i hi y
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    · simp only [iteratedDerivWithin_zero,ψ,zero_smul,h0]
    · rw [first_jet h₀ Ω h0 y (hu y 0 (by decide)), iteratedDerivWithin_one]
      have hd := ((hasDerivAt_id' (0 : ℝ)).mul_const (a y)).hasDerivWithinAt
        (s := Ico 0 T)
      simpa only [one_mul] using! (hd.derivWithin (uniqueDiffOn_Ico _ _ _ ht)).symm
  rw [hu x 1 (by decide)]
  have hl := log_jet hT hT Ω (smoothMetricFamily_of_potential w₀ χ hf)
    (smoothMetricFamily_of_potential w₀ χ hg) hp (k := 1) (by
      intro e z hz j hj
      exact metric_jet_of_potential hT hT w₀ χ hf hg (fun i hi ↦ he i (hi.trans hj)) e hz) x
  rw [hl,iteratedDerivWithin_one]
  have hm (t : ℝ) : w₀ + t • χ + ddC n X (ψ t) = w₀ + t • (-ricciForm w₀ h₀) := by
    have ha : χ + ddC n X a = -ricciForm w₀ h₀ := by
      dsimp only [a]
      rw [← ricciVolume_sub,hχ,ricciForm]
      abel
    dsimp only [ψ]
    rw [map_smul,add_assoc,← smul_add,ha]
  simp only [hm]
  have hd := (kahlerLog_variation h₀ (-ricciForm w₀ h₀) Ω x).hasDerivWithinAt
    (s := Ico 0 T)
  rw [hd.derivWithin (uniqueDiffOn_Ico _ _ _ ht),← neg_one_smul ℝ (ricciForm w₀ h₀),map_smul,neg_one_smul]
  rfl

/-- A single sequence of smooth functions, determined by the initial
data, gives all right derivatives of every solution. On every positive
affine background one can realize its finite jets by jointly smooth
potentials while keeping the perturbed metric Kähler on the whole interval.
Taking order ⌊k/2⌋ gives the required trial potential on page 15. -/
theorem exists_compatible_initial_jets (h₀ : IsKahler w₀) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) :
    ∃ F : ℕ → FunR, F 0 = 0 ∧ F 1 = volumeLogRatio (kahlerVolume w₀ h₀) Ω ∧
      F 2 = -scalarCurvature w₀ h₀ ∧
      (∀ S : ℝ, 0 < S → ∀ φ : ℝ → FunR,
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) S →
        φ 0 = 0 → (∀ t ∈ Ico 0 S, ∀ x : X, HasDerivWithinAt (fun r ↦ φ r x)
          (kahlerLog (w₀ + t • χ + ddC n X (φ t)) Ω x) (Ico 0 S) t) →
        ∀ j : ℕ, ∀ x : X, iteratedDerivWithin j (fun t ↦ φ t x) (Ico 0 S) 0 = F j x) ∧
      ∀ T : ℝ, 0 < T → (∀ t ∈ Ico 0 T, IsKahler (w₀ + t • χ)) → ∀ k : ℕ,
        ∃ ψ : ℝ → FunR, SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) T ∧
          ψ 0 = 0 ∧ (∀ t ∈ Ico 0 T, IsKahler (w₀ + t • χ + ddC n X (ψ t))) ∧
          (∀ j ≤ k+1, ∀ x : X, iteratedDerivWithin j (fun t ↦ ψ t x) (Ico 0 T) 0 = F j x) ∧
          ∀ j ≤ k, ∀ x : X, iteratedDerivWithin j (fun t ↦
            derivWithin (fun s ↦ ψ s x) (Ico 0 T) t -
              kahlerLog (w₀ + t • χ + ddC n X (ψ t)) Ω x) (Ico 0 T) 0 = 0 := by
  obtain ⟨U,hU,hnear⟩ := Metric.eventually_nhds_iff.mp (eventually_kahler_variation h₀ χ)
  have hB : ∀ t ∈ Ico 0 U, IsKahler (w₀ + t • χ) := by
    intro t ht
    exact hnear (by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]; exact ht.2)
  let a := fun j ↦ (construct_jets hU hB Ω j).choose
  have ha (j : ℕ) := (construct_jets hU hB Ω j).choose_spec
  have ht : (0 : ℝ) ∈ Ico 0 U := ⟨le_rfl,hU⟩
  let F : ℕ → FunR := fun j ↦
    ⟨fun x ↦ iteratedDerivWithin j (fun t ↦ a j t x) (Ico 0 U) 0,
      (ha j).1.contMDiff_timeJet ht j⟩
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · ext x
    exact congrArg (fun u : FunR ↦ u x) (ha 0).2.1
  · ext x
    exact first_jet h₀ Ω (ha 1).2.1 x ((ha 1).2.2.2.2 x 0 (by decide))
  · ext x
    exact second_jet hU h₀ Ω hχ (ha 2).1 (ha 2).2.1 (ha 2).2.2.2.1 (ha 2).2.2.2.2 x
  · intro S hS φ hφ h0 hd j x
    symm
    refine compare_jets hU hS Ω (ha j).1 hφ ((ha j).2.1.trans h0.symm)
      (ha j).2.2.2.1 (ha j).2.2.2.2 ?_ x
    intro y l _
    rw [iteratedDerivWithin_succ']
    refine iteratedDerivWithin_congr ?_ (show (0 : ℝ) ∈ Ico 0 S from ⟨le_rfl,hS⟩)
    intro t ht'
    exact (hd t ht' y).derivWithin (uniqueDiffOn_Ico _ _ t ht')
  intro T hT hb k
  obtain ⟨ψ,hψ,h0,_,hp,hj⟩ := construct_jets hT hb Ω (k+1)
  refine ⟨ψ,hψ,h0,hp,?_,fun j h x ↦ residual_jet hT Ω k hψ hp hj x j h⟩
  intro j h x
  symm
  exact compare_jets hU hT Ω (ha j).1 hψ ((ha j).2.1.trans h0.symm)
    (ha j).2.2.2.1 (ha j).2.2.2.2 (fun y l hl ↦ hj y l (hl.trans_le h)) x

/-- The trial potential and its residual are smooth past the fixed right
endpoint. The derivative orders match the floor bounds in §3.3 exactly. -/
theorem exists_trial_potential_past_endpoint (hT : 0 < T) (hb : ∀ t ∈ Icc 0 T, IsKahler (w₀ + t • χ))
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) :
    ∃ S : ℝ, T < S ∧ ∀ k : ℕ, ∃ ψ : ℝ → FunR,
      SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) S ∧
      ψ 0 = 0 ∧ (∀ t ∈ Ico 0 S, IsKahler (w₀ + t • χ + ddC n X (ψ t))) ∧
      (∀ R : ℝ, 0 < R → ∀ φ : ℝ → FunR,
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) R →
        φ 0 = 0 → (∀ t ∈ Ico 0 R, ∀ x : X, HasDerivWithinAt (fun r ↦ φ r x)
          (kahlerLog (w₀ + t • χ + ddC n X (φ t)) Ω x) (Ico 0 R) t) →
        ∀ j ≤ k / 2 + 1, ∀ x : X, iteratedDerivWithin j (fun t ↦ ψ t x) (Ico 0 S) 0 =
          iteratedDerivWithin j (fun t ↦ φ t x) (Ico 0 R) 0) ∧
      let H : X × ℝ → ℝ := fun p ↦ derivWithin (fun s ↦ ψ s p.1) (Ico 0 S) p.2 -
        kahlerLog (w₀ + p.2 • χ + ddC n X (ψ p.2)) Ω p.1
      SmoothScalarFamily (n := n) H S ∧
        ∀ j ≤ k / 2, ∀ x : X, iteratedDerivWithin j (fun t ↦ H (x,t)) (Ico 0 S) 0 = 0 := by
  have h₀ : IsKahler w₀ := by
    simpa only [zero_smul,add_zero] using hb 0 ⟨le_rfl,hT.le⟩
  obtain ⟨_,_,_,_,hsol,happ⟩ := exists_compatible_initial_jets h₀ Ω hχ
  obtain ⟨r,hr,hnear⟩ := Metric.eventually_nhds_iff.mp
    (eventually_kahler_variation (hb T ⟨hT.le,le_rfl⟩) χ)
  let S := T + r
  have hTS : T < S := lt_add_of_pos_right _ hr
  have hS := hT.trans hTS
  have hp : ∀ t ∈ Ico 0 S, IsKahler (w₀ + t • χ) := by
    intro t ht
    rcases le_total t T with hl | hl
    · exact hb _ ⟨ht.1,hl⟩
    have hd : dist (t-T) 0 < r := by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (sub_nonneg.mpr hl),sub_lt_iff_lt_add,add_comm]
      exact ht.2
    have h := hnear hd
    rwa [add_assoc,← add_smul,add_sub_cancel] at h
  refine ⟨S,hTS,?_⟩
  intro k
  obtain ⟨ψ,hψ,h0,hp',hj,hres⟩ := happ S hS hp (k / 2)
  refine ⟨ψ,hψ,h0,hp',?_,?_,hres⟩
  · intro R hR φ hφ hφ0 hd j hjk x
    exact (hj j hjk x).trans (hsol R hR φ hφ hφ0 hd j x).symm
  intro e t z ht hz
  obtain ⟨A,hA,hA'⟩ := (hψ e).derivWithin_time (uniqueDiffOn_Ico _ _) t z ht hz
  obtain ⟨B,hB,hB'⟩ := (smoothMetricFamily_of_potential w₀ χ hψ).locallySmooth_kahlerLog
    hp' Ω e t z ht hz
  exact ⟨A - B,hA.sub hB,hA'.sub hB'⟩

end KAWA
