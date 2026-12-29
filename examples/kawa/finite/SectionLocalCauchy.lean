module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Tactic.FinCases

/-!
# From complex differentiability to analyticity on an open bidisk

First bundle a continuous family of one-variable Cauchy integrals into
a holomorphic map with values in a Banach space of continuous functions.
Then apply the second Cauchy integral as a bounded linear functional.
-/

public section
noncomputable section
namespace KAWA
open Set Filter Metric Complex
open scoped Topology ContDiff
set_option maxHeartbeats 650000
set_option maxSynthPendingDepth 8

private theorem circle_evaluation {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {F : ℂ → C(K,ℂ)} {c : ℂ} {R : ℝ} (hF : CircleIntegrable F c R) (k : K) :
    (∮ z in C(c,R), F z) k = ∮ z in C(c,R), F z k := by
  let L : C(K,ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ k
  change L (∮ z in C(c,R), F z) = ∮ z in C(c,R), L (F z)
  unfold circleIntegral
  rw [← L.intervalIntegral_comp_comm hF.out]
  simp only [map_smul]

private theorem analytic_family {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {a : ℂ} {R : ℝ} (hR : 0 < R) (g : ℂ → K → ℂ)
    (hc : ContinuousOn (Function.uncurry g) ((closedBall a R) ×ˢ univ))
    (hd : ∀ k, DifferentiableOn ℂ (fun x ↦ g x k) (closedBall a R)) :
    ∃ F : ℂ → C(K,ℂ), AnalyticAt ℂ F a ∧ ∀ z ∈ ball a R, ∀ k, F z k = g z k := by
  let G : ℂ → C(K,ℂ) := fun x ↦ ContinuousMap.mkD (g x) 0
  have hG : ContinuousOn G (closedBall a R) := ContinuousMap.continuousOn_mkD_of_uncurry _ _ hc
  have he (z : ℂ) (hz : z ∈ closedBall a R) (k : K) : G z k = g z k := by
    refine ContinuousMap.mkD_apply_of_continuous ?_
    exact hc.comp_continuous (continuous_const.prodMk continuous_id) (fun k ↦ ⟨hz,mem_univ k⟩)
  have hi : CircleIntegrable G a R :=
    (hG.mono sphere_subset_closedBall).circleIntegrable hR.le
  have hs (z : ℂ) (hz : z ∈ ball a R) : z ∉ sphere a |R| := by
    rw [abs_of_pos hR]
    exact (mem_ball.mp hz).ne
  let F : ℂ → C(K,ℂ) := fun z ↦
    (2 * Real.pi * I)⁻¹ • ∮ w in C(a,R), (w - z)⁻¹ • G w
  have ha : DifferentiableOn ℂ F (ball a R) := by
    intro z hz
    exact ((hasDerivAt_circleIntegral_sub_inv_smul hi (hs z hz)).differentiableAt.const_smul
      (2 * Real.pi * I)⁻¹).differentiableWithinAt
  refine ⟨F,ha.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hR)),?_⟩
  intro z hz k
  have hj : CircleIntegrable (fun w ↦ (w - z)⁻¹ • G w) a R := by
    simpa only [zpow_neg_one] using hi.sub_zpow_smul (-1) (hs z hz)
  have hc' : DiffContOnCl ℂ (fun w ↦ g w k) (ball a R) :=
    ((hd k).mono closure_ball_subset_closedBall).diffContOnCl
  rw [show F z k = (2 * Real.pi * I)⁻¹ • (∮ w in C(a,R), (w - z)⁻¹ • G w) k from rfl,
    circle_evaluation hj]
  refine Eq.trans ?_ (hc'.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz)
  apply congrArg ((2 * Real.pi * I)⁻¹ • ·)
  apply circleIntegral.integral_congr hR.le
  intro w hw
  change (w - z)⁻¹ • G w k = _
  rw [he w (sphere_subset_closedBall hw)]

private theorem circle_functional (a : ℂ) {R : ℝ} (hR : 0 < R) :
    letI : CompactSpace (sphere a R) := isCompact_iff_compactSpace.mp (isCompact_sphere a R)
    ∃ L : C(↥(sphere a R),ℂ) →L[ℂ] ℂ,
      ∀ F : C(↥(sphere a R),ℂ), ∀ g : ℂ → ℂ,
        (∀ z : ↥(sphere a R), F z = g z) → L F = ∮ z in C(a,R), g z := by
  classical
  let K := ↥(sphere a R)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_sphere a R)
  let G : C(K,ℂ) → ℂ → ℂ := fun f z ↦ if hz : z ∈ sphere a R then f ⟨z,hz⟩ else 0
  have he (f : C(K,ℂ)) (z : ℂ) (hz : z ∈ sphere a R) : G f z = f ⟨z,hz⟩ := dite_eq_left hz
  have hi (f : C(K,ℂ)) : CircleIntegrable (G f) a R := by
    apply ContinuousOn.circleIntegrable hR.le
    rw [continuousOn_iff_continuous_domRestrict]
    exact f.continuous.congr (fun z ↦ (he f z.val z.property).symm)
  let L : C(K,ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ ∮ z in C(a,R), G f z
      map_add' := by
        intro f g
        rw [← circleIntegral.integral_add (hi f) (hi g)]
        exact circleIntegral.integral_congr hR.le (fun z hz ↦ by
          rw [he (f + g) _ hz,he f _ hz,he g _ hz];rfl)
      map_smul' := by
        intro c f
        rw [RingHom.id_apply,← circleIntegral.integral_smul]
        exact circleIntegral.integral_congr hR.le (fun z hz ↦ by
          rw [he (c • f) _ hz,he f _ hz];rfl) }
  have hb (f : C(K,ℂ)) : ‖L f‖ ≤ (2 * Real.pi * R) * ‖f‖ :=
    circleIntegral.norm_integral_le_of_norm_le_const (f := G f) (C := ‖f‖) hR.le fun z hz ↦ by
      rw [he _ _ hz]
      exact f.norm_coe_le_norm _
  refine ⟨L.mkContinuous _ hb,?_⟩
  intro F g h
  exact circleIntegral.integral_congr hR.le (fun z hz ↦ (he _ _ hz).trans (h ⟨z,hz⟩))

local notation "V" => (Fin 2 → ℂ)

/-- Joint complex analyticity at each interior point of a domain of complex
differentiability in dimension two. -/
theorem analyticAt_of_differentiableOn_surface {f : V → ℂ} {s : Set V} {p : V}
    (hd : DifferentiableOn ℂ f s) (hs : s ∈ 𝓝 p) : AnalyticAt ℂ f p := by
  obtain ⟨R,hR,hB⟩ := nhds_basis_closedBall.mem_iff.mp hs
  have hmap {z w : ℂ} (hz : z ∈ closedBall (p 0) R) (hw : w ∈ closedBall (p 1) R) :
      (![z,w] : V) ∈ s := by
    apply hB
    apply (dist_pi_le_iff hR.le).mpr
    intro i
    fin_cases i
    · exact hz
    exact hw
  let K := ↥(sphere (p 1) R)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc : ContinuousOn (fun u : ℂ × K ↦ f ![u.1,u.2.val]) (closedBall (p 0) R ×ˢ univ) := by
    refine hd.continuousOn.comp (f := fun u : ℂ × K ↦ (![u.1,u.2.val] : V)) ?_ ?_
    · refine (continuous_pi fun i ↦ ?_).continuousOn
      fin_cases i
      · exact continuous_fst
      exact continuous_subtype_val.comp continuous_snd
    exact fun u hu ↦ hmap hu.1 (sphere_subset_closedBall u.2.property)
  have hv (k : K) : DifferentiableOn ℂ (fun z ↦ f ![z,k.val]) (closedBall (p 0) R) := by
    refine hd.comp (f := fun z : ℂ ↦ (![z,k.val] : V)) ?_ ?_
    · refine (differentiable_pi.mpr fun i ↦ ?_).differentiableOn
      fin_cases i
      · exact differentiable_id
      exact differentiable_const _
    exact fun _ hz ↦ hmap hz (sphere_subset_closedBall k.property)
  obtain ⟨F,hF,hf⟩ := analytic_family (a := p 0) hR (fun z (k : K) ↦ f ![z,k.val]) hc hv
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  have hne (k : K) {w : ℂ} (hw : w ∈ closedBall (p 1) r) : k.val - w ≠ 0 :=
    sub_ne_zero.mpr (ne_of_mem_of_not_mem k.property
      (show w ∉ sphere (p 1) R from (lt_of_le_of_lt (mem_closedBall.mp hw) hrR).ne))
  obtain ⟨G,hG,hg⟩ := analytic_family (a := p 1) hr (fun w (k : K) ↦ (k.val - w)⁻¹)
    (by
      exact ((continuous_subtype_val.comp continuous_snd).sub continuous_fst).continuousOn.inv₀
        (fun u hu ↦ hne u.2 hu.1))
    (fun k ↦ (differentiableOn_const _).sub differentiableOn_id |>.inv fun _ hw ↦ hne k hw)
  let P : Fin 2 → V →L[ℂ] ℂ := fun i ↦ ContinuousLinearMap.proj i
  have hFG := (hG.comp (f := P 1) (x := p) ((P 1).analyticAt p)).mul (hF.comp (f := P 0) (x := p) ((P 0).analyticAt p))
  obtain ⟨L,hL⟩ := circle_functional (p 1) hR
  have hI : AnalyticAt ℂ ((2 * Real.pi * I)⁻¹ • (L ∘ ((G ∘ P 1) * (F ∘ P 0)))) p :=
    ((L.analyticAt _).comp hFG).const_smul
  refine hI.congr ?_
  filter_upwards [((P 0).continuous.tendsto p).eventually
    (isOpen_ball.eventually_mem (mem_ball_self hR)),
    ((P 1).continuous.tendsto p).eventually (isOpen_ball.eventually_mem (mem_ball_self hr))]
    with y hy₀ hy₁
  have h₀ : y 0 ∈ ball (p 0) R := hy₀
  have h₁ : y 1 ∈ ball (p 1) r := hy₁
  have hd' : DifferentiableOn ℂ (fun w ↦ f ![y 0,w]) (closedBall (p 1) R) := by
    refine hd.comp (f := fun w : ℂ ↦ (![y 0,w] : V)) ?_ ?_
    · refine (differentiable_pi.mpr fun i ↦ ?_).differentiableOn
      fin_cases i
      · exact differentiable_const _
      exact differentiable_id
    exact fun _ hw ↦ hmap (ball_subset_closedBall h₀) hw
  change (2 * Real.pi * I)⁻¹ • L (G (y 1) * F (y 0)) = f y
  rw [hL _ (fun w ↦ (w - y 1)⁻¹ • f ![y 0,w]) (fun k ↦ by
    change G (y 1) k * F (y 0) k = _
    rw [hf _ h₀,hg _ h₁]
    rfl)]
  have hc' : DiffContOnCl ℂ (fun w ↦ f ![y 0,w]) (ball (p 1) R) :=
    (hd'.mono closure_ball_subset_closedBall).diffContOnCl
  exact (hc'.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (ball_subset_ball hrR.le h₁)).trans
    (congrArg f (by ext i; fin_cases i <;> rfl))

end KAWA
