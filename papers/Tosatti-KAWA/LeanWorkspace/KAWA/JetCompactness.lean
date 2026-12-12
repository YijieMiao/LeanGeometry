module

public import LeanWorkspace.KAWA.MetricTrace
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# Local smooth compactness in finite dimensional spaces

Each ultrafilter refining the time tail gives a simultaneous limit in all
charts and orders. Local bounds on the next derivative give equicontinuity.
-/

public section
namespace KAWA
open Set Filter Metric
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {s : Set E}

private theorem jet_finiteDimensional (m : ℕ) : FiniteDimensional ℝ (E [×m]→L[ℝ] F) := by
  induction m with
  | zero =>
    let L := continuousMultilinearCurryFin0 ℝ E F
    exact FiniteDimensional.of_injective L.toLinearEquiv.toLinearMap L.injective
  | succ m ih =>
    let : FiniteDimensional ℝ (E [×m]→L[ℝ] F) := ih
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) ↦ E) F
    exact FiniteDimensional.of_injective L.toLinearEquiv.toLinearMap L.injective

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
private theorem jet_point_limit (u : Ultrafilter ℝ) (f : ℝ → E → F)
    (hb : ∀ K : Set E, IsCompact K → K ⊆ s → ∃ C : ℝ, ∀ᶠ t in (u : Filter ℝ),
      ∀ x ∈ K, ‖f t x‖ ≤ C) :
    ∃ g : E → F, ∀ x ∈ s, Tendsto (fun t ↦ f t x) u (𝓝 (g x)) := by
  have h (x : E) : ∃ y : F, x ∈ s → Tendsto (fun t ↦ f t x) u (𝓝 y) := by
    by_cases hx : x ∈ s
    · obtain ⟨C,hC⟩ := hb {x} isCompact_singleton (singleton_subset_iff.mpr hx)
      let v := Ultrafilter.map (fun t ↦ f t x) u
      have hv : closedBall (0 : F) C ∈ v := by
        change ∀ᶠ t in (u : Filter ℝ), f t x ∈ closedBall (0 : F) C
        filter_upwards [hC] with t ht
        rw [mem_closedBall,dist_zero_right]
        exact ht x (mem_singleton _)
      obtain ⟨y,_,hy⟩ := (isCompact_closedBall (0 : F) C).ultrafilter_le_nhds' v hv
      refine ⟨y,fun _ ↦ ?_⟩
      rw [show (v : Filter F) = _ from Ultrafilter.coe_map _ _] at hy
      exact hy
    · exact ⟨0,fun h ↦ False.elim (hx h)⟩
  choose g hg using h
  exact ⟨g,hg⟩

omit [FiniteDimensional ℝ F] in
private theorem jet_local_uniform (u : Ultrafilter ℝ) (hs : IsOpen s) (f : ℝ → E → F) (g : E → F)
    (hf : ∀ t, ∀ x ∈ s, DifferentiableAt ℝ (f t) x)
    (hg : ∀ x ∈ s, Tendsto (fun t ↦ f t x) u (𝓝 (g x)))
    (hb : ∀ K : Set E, IsCompact K → K ⊆ s → ∃ C : ℝ, ∀ᶠ t in (u : Filter ℝ),
      ∀ x ∈ K, ‖fderiv ℝ (f t) x‖ ≤ C) :
    TendstoLocallyUniformlyOn f g u s := by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε x hx
  obtain ⟨r,hr,hrs⟩ := nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
  obtain ⟨C,hC⟩ := hb _ (isCompact_closedBall x r) hrs
  have hLip : ∀ᶠ t in (u : Filter ℝ), ∀ y ∈ closedBall x r,
      dist (f t y) (f t x) ≤ C * ‖y-x‖ := by
    filter_upwards [hC] with t ht y hy
    rw [dist_eq_norm]
    exact (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ hf t z (hrs hz)) ht (mem_closedBall_self hr.le) hy
  have hgLip (y : E) (hy : y ∈ closedBall x r) : dist (g y) (g x) ≤ C * ‖y-x‖ :=
    le_of_tendsto ((hg y (hrs hy)).dist (hg x hx)) (hLip.mono fun t ht ↦ ht y hy)
  have hδ : ∀ᶠ y in 𝓝 x, C * ‖y-x‖ < ε / 3 := by
    have h : Continuous (fun y : E ↦ C * ‖y-x‖) :=
      continuous_const.mul (continuous_id.sub continuous_const).norm
    exact (h.tendsto x).eventually (gt_mem_nhds (by simp [hε]))
  refine ⟨closedBall x r ∩ {y | C * ‖y-x‖ < ε / 3},
    mem_nhdsWithin_of_mem_nhds (inter_mem (closedBall_mem_nhds _ hr) hδ),?_⟩
  filter_upwards [hLip,Metric.tendsto_nhds.mp (hg x hx) _ (show 0 < ε/3 by positivity)]
    with t ht htx y hy
  have hd := ht y hy.1
  rw [dist_comm] at hd htx
  have hsmall : C * ‖y-x‖ < ε / 3 := hy.2
  linarith only [hd,htx,hgLip y hy.1,hsmall,dist_triangle (g y) (g x) (f t y),
    dist_triangle (g x) (f t x) (f t y)]

/-- An ultrafilter on the time parameter admits a simultaneous smooth
limit on any open set where all spatial derivatives have eventual bounds
on compact subsets. No common time or bound across orders is required. -/
theorem smooth_limit_of_local_bounds (u : Ultrafilter ℝ) (hs : IsOpen s) (f : ℝ → E → F)
    (hf : ∀ t, ∀ x ∈ s, ContDiffAt ℝ ∞ (f t) x)
    (hb : ∀ (m : ℕ) (K : Set E), IsCompact K → K ⊆ s →
      ∃ C : ℝ, ∀ᶠ t in (u : Filter ℝ), ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f t) x‖ ≤ C) :
    ∃ g : E → F, ContDiffOn ℝ ∞ g s ∧
      ∀ (m : ℕ) (K : Set E), IsCompact K → K ⊆ s →
        TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m (f t)) (iteratedFDeriv ℝ m g) u K := by
  have h (m : ℕ) : ∃ G : E → E [×m]→L[ℝ] F,
      TendstoLocallyUniformlyOn (fun t ↦ iteratedFDeriv ℝ m (f t)) G u s := by
    let : FiniteDimensional ℝ (E [×m]→L[ℝ] F) := jet_finiteDimensional m
    obtain ⟨G,hG⟩ := jet_point_limit u (fun t ↦ iteratedFDeriv ℝ m (f t)) (hb m)
    refine ⟨G,jet_local_uniform u hs _ _
      (fun t x hx ↦ ((hf t x hx).of_le (show ↑(m+1 : ℕ) ≤ ∞ by simp)).differentiableAt_iteratedFDeriv
        (Nat.cast_lt.2 m.lt_succ_self)) hG ?_⟩
    intro K hK hKs
    simp_rw [norm_fderiv_iteratedFDeriv]
    exact hb (m+1) K hK hKs
  choose G hG using h
  let L (m : ℕ) := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) ↦ E) F
  have hd (m : ℕ) (x : E) (hx : x ∈ s) :
      HasFDerivAt (G m) (L m (G (m+1) x)) x := by
    have hu : TendstoLocallyUniformlyOn
        (fun t ↦ fderiv ℝ (iteratedFDeriv ℝ m (f t))) (L m ∘ G (m+1)) u s := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hs]
      intro K hKs hK
      exact (L m).isometry.uniformContinuous.comp_tendstoUniformlyOn
        ((tendstoLocallyUniformlyOn_iff_forall_isCompact hs).mp (hG (m+1)) K hKs hK)
    exact hasFDerivAt_of_tendstoLocallyUniformlyOn hs hu
      (fun t y hy ↦ (((hf t y hy).of_le (show ↑(m+1 : ℕ) ≤ ∞ by simp)).differentiableAt_iteratedFDeriv
        (Nat.cast_lt.2 m.lt_succ_self)).hasFDerivAt)
      (fun y hy ↦ (hG m).tendsto_at hy) hx
  let g := continuousMultilinearCurryFin0 ℝ E F ∘ G 0
  have he (m : ℕ) : EqOn (iteratedFDeriv ℝ m g) (G m) s := by
    induction m with
    | zero =>
      intro x _
      exact (continuousMultilinearCurryFin0 ℝ E F).symm_apply_apply (G 0 x)
    | succ m ih =>
      intro x hx
      have hnear : iteratedFDeriv ℝ m g =ᶠ[𝓝 x] G m :=
        (hs.eventually_mem hx).mono fun y hy ↦ ih hy
      apply (L m).injective
      exact hnear.fderiv_eq.trans (hd m x hx).fderiv
  refine ⟨g,?_,fun m K hK hKs ↦
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hs).mp
      ((hG m).congr_right (he m).symm) K hKs hK⟩
  apply contDiffOn_of_differentiableOn (n := ⊤)
  intro m _
  have hdiff : DifferentiableOn ℝ (G m) s :=
    fun x hx ↦ (hd m x hx).differentiableAt.differentiableWithinAt
  exact hdiff.congr ((iteratedFDerivWithin_of_isOpen m hs).trans (he m))

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "Alt" => (V [⋀^Fin 2]→L[ℝ] ℝ)

private theorem form_finiteDimensional : FiniteDimensional ℝ Alt := by
  let : FiniteDimensional ℝ (V [×2]→L[ℝ] ℝ) := jet_finiteDimensional 2
  let A : Alt →ₗᵢ[ℝ] (V [×2]→L[ℝ] ℝ) := ContinuousAlternatingMap.toContinuousMultilinearMapLI
  exact FiniteDimensional.of_injective A.toLinearMap A.injective

private theorem jet_exterior_limit (u : Ultrafilter ℝ) (f : ℝ → V → Alt) (g : V → Alt)
    (z : V) (h : Tendsto (fun t ↦ iteratedFDeriv ℝ 1 (f t) z) u
      (𝓝 (iteratedFDeriv ℝ 1 g z))) :
    Tendsto (fun t ↦ extDeriv (f t) z) u (𝓝 (extDeriv g z)) := by
  let A := continuousMultilinearCurryFin1 ℝ V Alt
  have he (v : V → Alt) : A (iteratedFDeriv ℝ 1 v z) = fderiv ℝ v z := by
    apply A.symm.injective
    rw [A.symm_apply_apply]
    apply ContinuousMultilinearMap.ext
    intro y
    exact iteratedFDeriv_one_apply y
  have hd := (A.continuous.tendsto _).comp h
  simp only [Function.comp_def,he] at hd
  exact ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℝ (n := 2)).continuous.tendsto _).comp hd

open Matrix in
private theorem closed_form_of_jet_limit (u : Ultrafilter ℝ) (w : ℝ → ↥(closedForms n X))
    (b : RawForm n X) (hoff : ∀ e z, z ∉ e.val.target → b e z = 0)
    (hs : ∀ e z, z ∈ e.val.target → ContDiffAt ℝ ∞ (b e) z)
    (h : ∀ (e : Chart n X) (z : V), z ∈ e.val.target → ∀ m : ℕ,
      Tendsto (fun t ↦ iteratedFDeriv ℝ m ((w t).val e) z) u (𝓝 (iteratedFDeriv ℝ m (b e) z))) :
    b ∈ closedForms n X := by
  have hp (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
      Tendsto (fun t ↦ (w t).val e z) u (𝓝 (b e z)) :=
    ((continuousMultilinearCurryFin0 ℝ V Alt).continuous.tendsto _).comp (h e z hz 0)
  have hev (e : Chart n X) (z : V) (hz : z ∈ e.val.target) (v : Fin 2 → V) :
      Tendsto (fun t ↦ (w t).val e z v) u (𝓝 (b e z v)) :=
    ((ContinuousAlternatingMap.apply ℝ V ℝ v).continuous.tendsto _).comp (hp e z hz)
  refine ⟨hoff,?_,?_⟩
  · intro e z hz
    refine ⟨hs e z hz,?_,formMatrix b e z,?_,?_⟩
    · exact tendsto_nhds_unique (jet_exterior_limit u (fun t ↦ (w t).val e) (b e) z (h e z hz 1))
        (tendsto_const_nhds.congr fun t ↦ ((w t).property.2.1 e z hz).2.1.symm)
    all_goals
      have hm : Tendsto (fun t ↦ metricMatrix (w t) e z) u (𝓝 (formMatrix b e z)) := by
        refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
        have he (v : V) := (Complex.continuous_ofReal.tendsto _).comp
          ((hev e z hz ![Pi.single i 1,v]).div_const 2)
        exact (he (Complex.I • Pi.single j 1)).add ((he (Pi.single j 1)).mul_const Complex.I)
    · exact Matrix.isClosed_setOfPred_isHermitian.mem_of_tendsto hm
        (Eventually.of_forall fun t ↦ metricMatrix_isHermitian (w t) e hz)
    · intro v y
      have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦
          2 * (star v ⬝ᵥ (M *ᵥ y)).im) := continuous_const.mul
        (Complex.continuous_im.comp (continuous_const.dotProduct
          (continuous_id.matrix_mulVec continuous_const)))
      exact tendsto_nhds_unique (hev e z hz ![v,y])
        (((hc.tendsto _).comp hm).congr fun t ↦ (metricMatrix_eval (w t) e hz v y).symm)
  · intro e f z hz hx v y
    exact tendsto_nhds_unique (hev e z hz ![v,y])
      ((hev f _ (f.val.map_source hx) _).congr fun t ↦ ((w t).property.2.2 e f z hz hx v y).symm)

/-- Smooth local convergence of closed real (1,1)-forms preserves every
overlap rule, the Hermitian symmetry, and closedness. -/
theorem closedForms_limit_of_local_bounds (u : Ultrafilter ℝ) (w : ℝ → ↥(closedForms n X))
    (hb : ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
      ∃ C : ℝ, ∀ᶠ t in (u : Filter ℝ), ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m ((w t).val e) x‖ ≤ C) :
    ∃ b : ↥(closedForms n X), ∀ (e : Chart n X) (m : ℕ) (K : Set V),
      IsCompact K → K ⊆ e.val.target →
        TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m ((w t).val e))
          (iteratedFDeriv ℝ m (b.val e)) u K := by
  classical
  let : FiniteDimensional ℝ Alt := form_finiteDimensional
  have h (e : Chart n X) := smooth_limit_of_local_bounds u e.val.open_target
    (fun t ↦ (w t).val e) (fun t x hx ↦ ((w t).property.2.1 e x hx).1) (hb e)
  choose g hsm hlim using h
  let b : RawForm n X := fun e ↦ e.val.target.indicator (g e)
  have he (e : Chart n X) (x : V) (hx : x ∈ e.val.target) : g e =ᶠ[𝓝 x] b e :=
    (e.val.open_target.eventually_mem hx).mono fun y hy ↦ (indicator_of_mem hy (g e)).symm
  have hu (e : Chart n X) (m : ℕ) (K : Set V) (hK : IsCompact K) (hKs : K ⊆ e.val.target) :
      TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m ((w t).val e))
          (iteratedFDeriv ℝ m (b e)) u K :=
    (hlim e m K hK hKs).congr_right
      (fun x hx ↦ ((he e x (hKs hx)).iteratedFDeriv ℝ m).eq_of_nhds)
  refine ⟨⟨b,closed_form_of_jet_limit u w b (fun e x hx ↦ indicator_of_notMem hx (g e))
    ?_ ?_⟩,hu⟩
  · exact fun e x hx ↦ ((hsm e).contDiffAt (e.val.open_target.mem_nhds hx)).congr_of_eventuallyEq
      (he e x hx).symm
  · exact fun e x hx m ↦ (hu e m {x} isCompact_singleton
      (singleton_subset_iff.mpr hx)).tendsto_at (mem_singleton x)

end KAWA
