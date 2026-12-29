module

public import SmoothDet
public import SmoothLog
import all SmoothDet
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import all LeanGeometry.KahlerRicciFlow.MetricPerturbation

/-!
# The logarithmic determinant for two moving matrix families

The graph lifts of the individual entries need only agree locally in
the parameter. The two reference densities may differ. Their logarithms
are lifted by a uniform Lipschitz bound on a positive compact interval.
-/

public section
namespace LeanGeometry.holderGraph
open Filter Set
open scoped Topology ContDiff ENNReal Matrix.Norms.Elementwise ComplexOrder

variable {P Q : Type*} {a b : Q → P} {d : Q → ℝ} {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}
local notation "G" => (holderGraph a b d)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

set_option maxHeartbeats 1250000

private theorem base_log (u : G) {c : ℝ} (hc : 0 < c) (hu : ∀ p, c ≤ u.val.1 p) :
    ∃ v : G, ∀ p, v.val.1 p = Real.log (u.val.1 p) := by
  have hs : ContDiffOn ℝ 1 Real.log (Icc c ‖u‖) :=
    Real.contDiffOn_log.mono fun _ hp => (hc.trans_le hp.1).ne'
  obtain ⟨K,hK⟩ := hs.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hs.continuousOn
  obtain ⟨hv,hd⟩ := (norm_le_iff u (norm_nonneg _)).mp le_rfl
  have hm (p : P) : u.val.1 p ∈ Icc c ‖u‖ :=
    ⟨hu p, (le_abs_self _).trans (hv p)⟩
  refine exists_of_bound (C := max B (K * ‖u‖)) (fun p => Real.log (u.val.1 p))
    (fun p => (hB _ (hm p)).trans (le_max_left _ _)) ?_
  intro q
  have hl := hK.dist_le_mul _ (hm (a q)) _ (hm (b q))
  rw [dist_eq_norm,dist_eq_norm] at hl
  have hq := hd q
  rw [norm_div] at hq ⊢
  refine (div_le_div_of_nonneg_right hl (norm_nonneg _)).trans ?_
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hq K.coe_nonneg).trans (le_max_right _ _)

private theorem lift_log_germ (f : E → G) (hf : ContDiffAt ℝ ∞ f x₀)
    {c : ℝ} (hc : 0 < c) (hu : ∀ p, c ≤ (f x₀).val.1 p) :
    ∃ F : E → G, ContDiffAt ℝ ∞ F x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, 0 < (f x).val.1 p ∧
        (F x).val.1 p = Real.log ((f x).val.1 p) := by
  obtain ⟨u,hu'⟩ := base_log (f x₀) hc hu
  obtain ⟨g,_,hg,_,_,he⟩ := exists_smooth_log_ratio (f x₀) hc hu
  refine ⟨fun x => g (f x) + u, (hg.comp _ hf).add contDiffAt_const, ?_⟩
  filter_upwards [hf.continuousAt.eventually he] with x hx
  intro p
  obtain ⟨hp,heq⟩ := hx p
  refine ⟨hp, ?_⟩
  change (g (f x)).val.1 p + u.val.1 p = _
  rw [heq,hu',Real.log_div hp.ne' (hc.trans_le (hu p)).ne',sub_add_cancel]

private theorem local_det_lift (A : E → P → M)
    (hA : ∀ i j,
      (∃ u : E → G, ContDiffAt ℝ ∞ u x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = (A x p i j).re) ∧
      (∃ v : E → G, ContDiffAt ℝ ∞ v x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (v x).val.1 p = (A x p i j).im)) :
    ∃ F : E → G, ContDiffAt ℝ ∞ F x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, (F x).val.1 p = (A x p).det.re := by
  choose u hu eu using fun i j => (hA i j).1
  choose v hv ev using fun i j => (hA i j).2
  let B := fun x p => Matrix.of (fun i j => Complex.mk ((u i j x).val.1 p) ((v i j x).val.1 p))
  have hb (i j : Fin n) :
      SmoothPolynomial.SmoothLiftC a b d x₀ (fun x p => B x p i j) :=
    ⟨⟨u i j,hu i j,fun _ _ => rfl⟩,⟨v i j,hv i j,fun _ _ => rfl⟩⟩
  obtain ⟨F,hF,he⟩ := SmoothPolynomial.det_lift B hb
  have hu' := eventually_all.mpr (fun i => eventually_all.mpr (eu i))
  have hv' := eventually_all.mpr (fun i => eventually_all.mpr (ev i))
  refine ⟨F,hF,?_⟩
  filter_upwards [hu',hv'] with x hx hy
  intro p
  have h : B x p = A x p :=
    Matrix.ext fun i j => Complex.ext (hx i j p) (hy i j p)
  exact (he x p).trans (congrArg (fun m : M => m.det.re) h)

private theorem local_log_det_lift (A : E → P → M)
    {c : ℝ} (hc : 0 < c) (hp : ∀ p, c ≤ (A x₀ p).det.re)
    (hA : ∀ i j,
      (∃ u : E → G, ContDiffAt ℝ ∞ u x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = (A x p i j).re) ∧
      (∃ v : E → G, ContDiffAt ℝ ∞ v x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (v x).val.1 p = (A x p i j).im)) :
    ∃ F : E → G, ContDiffAt ℝ ∞ F x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, 0 < (A x p).det.re ∧
        (F x).val.1 p = Real.log (A x p).det.re := by
  obtain ⟨D,hD,he⟩ := local_det_lift A hA
  obtain ⟨F,hF,h⟩ := lift_log_germ D hD hc
    (fun p => (hp p).trans_eq (he.self_of_nhds p).symm)
  refine ⟨F,hF,?_⟩
  filter_upwards [he,h] with x hx hx'
  intro p
  rw [← hx]
  exact hx' p

/-- Log determinant ratio with two moving matrices. Local entry lifts and
a common positive lower bound at the base parameter suffice. No reality
assumption on the complex determinants or affine parameter dependence is used. -/
theorem exists_shift_log (A B : E → P → M)
    (h₀ : ∃ c : ℝ, 0 < c ∧ ∀ p, c ≤ (A x₀ p).det.re ∧ c ≤ (B x₀ p).det.re)
    (hA : ∀ i j,
      (∃ u : E → G, ContDiffAt ℝ ∞ u x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = (A x p i j).re) ∧
      (∃ v : E → G, ContDiffAt ℝ ∞ v x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (v x).val.1 p = (A x p i j).im))
    (hB : ∀ i j,
      (∃ u : E → G, ContDiffAt ℝ ∞ u x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = (B x p i j).re) ∧
      (∃ v : E → G, ContDiffAt ℝ ∞ v x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (v x).val.1 p = (B x p i j).im)) :
    ∃ F : E → G, ContDiffAt ℝ ∞ F x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, 0 < (A x p).det.re ∧ 0 < (B x p).det.re ∧
        (F x).val.1 p = Real.log ((B x p).det.re / (A x p).det.re) := by
  obtain ⟨c,hc,h⟩ := h₀
  obtain ⟨U,hU,eU⟩ := local_log_det_lift A hc (fun p => (h p).1) hA
  obtain ⟨V,hV,eV⟩ := local_log_det_lift B hc (fun p => (h p).2) hB
  refine ⟨fun x => V x - U x,hV.sub hU,?_⟩
  filter_upwards [eU,eV] with x hu hv
  intro p
  obtain ⟨ha,hu'⟩ := hu p
  obtain ⟨hb,hv'⟩ := hv p
  refine ⟨ha,hb,?_⟩
  change (V x).val.1 p - (U x).val.1 p = _
  rw [hu',hv',Real.log_div hb.ne' ha.ne']

omit [NormedSpace ℝ E] in
/-- A compact set of positive base matrices permits a common neighbourhood
for Hermitian perturbations whose real and imaginary entries have continuous
graph lifts. The space of evaluation points requires no topology. -/
theorem eventually_shift_posDef (A : E → P → M)
    (hc : IsCompact (range (A x₀))) (hp : ∀ p, (A x₀ p).PosDef)
    (hh : ∀ᶠ x in 𝓝 x₀, ∀ p, (A x p).IsHermitian)
    (hA : ∀ i j,
      (∃ u : E → G, ContinuousAt u x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = (A x p i j).re) ∧
      (∃ v : E → G, ContinuousAt v x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (v x).val.1 p = (A x p i j).im)) :
    ∀ᶠ x in 𝓝 x₀, ∀ p, (A x p).PosDef := by
  have hpos : ∀ M' ∈ range (A x₀), M'.PosDef := by
    rintro _ ⟨p,rfl⟩
    exact hp p
  obtain ⟨r,hr,hball⟩ := KAWA.uniform_posDef hc hpos
  have hv (g : G) (p : P) : ‖g.val.1 p‖ ≤ ‖g‖ :=
    ((norm_le_iff g (norm_nonneg _)).mp le_rfl).1 p
  have hsmall : ∀ᶠ x in 𝓝 x₀, ∀ i j, ∀ p : P, ‖(A x p - A x₀ p) i j‖ < r := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    obtain ⟨⟨u,hu,eu⟩,⟨v,hv',ev⟩⟩ := hA i j
    have hlt : ∀ᶠ x in 𝓝 x₀, ‖u x - u x₀‖ + ‖v x - v x₀‖ < r :=
      ((hu.sub continuousAt_const).norm.add (hv'.sub continuousAt_const).norm).tendsto.eventually
        (gt_mem_nhds (by simpa using hr))
    filter_upwards [hlt,eu,ev] with x hx he hf
    intro p
    apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
    rw [Matrix.sub_apply,Complex.sub_re,Complex.sub_im,← he p,← hf p,← eu.self_of_nhds p,
      ← ev.self_of_nhds p,← Real.norm_eq_abs,← Real.norm_eq_abs]
    exact (add_le_add (hv (u x - u x₀) p) (hv (v x - v x₀) p)).trans_lt hx
  filter_upwards [hsmall,hh] with x hx he
  intro p
  have h := hball (A x₀ p) (mem_range_self p) (A x p - A x₀ p)
    ((he p).sub (hp p).isHermitian) ((Matrix.norm_lt_iff hr).mpr fun i j => hx i j p)
  rwa [add_sub_cancel] at h

private theorem log_on_positive_compact (A : E → P → M)
    (hc : IsCompact (range (A x₀))) (hp : ∀ p, (A x₀ p).PosDef)
    (hh : ∀ᶠ x in 𝓝 x₀, ∀ p, (A x p).IsHermitian)
    (hA : ∀ i j,
      (∃ u : E → G, ContDiffAt ℝ ∞ u x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = (A x p i j).re) ∧
      (∃ v : E → G, ContDiffAt ℝ ∞ v x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (v x).val.1 p = (A x p i j).im)) :
    ∃ F : E → G, ContDiffAt ℝ ∞ F x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p,
      (A x p).PosDef ∧ (F x).val.1 p = Real.log (A x p).det.re := by
  have hpos : ∀ T ∈ range (A x₀), 0 < T.det.re := by
    rintro _ ⟨p,rfl⟩
    exact (Complex.pos_iff.mp (hp p).det_pos).1
  have hdet : ContinuousOn (fun T : M => T.det.re) (range (A x₀)) :=
    (Complex.continuous_re.comp (continuous_id (X := M)).matrix_det).continuousOn
  obtain ⟨c,hc',hb⟩ := hc.exists_forall_le' hdet hpos
  obtain ⟨F,hF,he⟩ := local_log_det_lift A (x₀ := x₀) hc'
    (fun p => hb _ (mem_range_self p)) hA
  have h := eventually_shift_posDef (a := a) (b := b) (d := d) A hc hp hh (by
    intro i j
    obtain ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := hA i j
    exact ⟨⟨u,hu.continuousAt,eu⟩,⟨v,hv.continuousAt,ev⟩⟩)
  refine ⟨F,hF,?_⟩
  filter_upwards [he,h] with x hx hx'
  exact fun p => ⟨hx' p,(hx p).2⟩

/-- Smooth graph-valued logarithmic ratio with persistence of both positivity
constraints. Compactness of the two images is only required at the base point. -/
theorem exists_shift_log_posDef (A B : E → P → M)
    (hAc : IsCompact (range (A x₀))) (hBc : IsCompact (range (B x₀)))
    (hAp : ∀ p, (A x₀ p).PosDef) (hBp : ∀ p, (B x₀ p).PosDef)
    (hAh : ∀ᶠ x in 𝓝 x₀, ∀ p, (A x p).IsHermitian)
    (hBh : ∀ᶠ x in 𝓝 x₀, ∀ p, (B x p).IsHermitian)
    (hA : ∀ i j,
      (∃ u : E → G, ContDiffAt ℝ ∞ u x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = (A x p i j).re) ∧
      (∃ v : E → G, ContDiffAt ℝ ∞ v x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (v x).val.1 p = (A x p i j).im))
    (hB : ∀ i j,
      (∃ u : E → G, ContDiffAt ℝ ∞ u x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (u x).val.1 p = (B x p i j).re) ∧
      (∃ v : E → G, ContDiffAt ℝ ∞ v x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ p, (v x).val.1 p = (B x p i j).im)) :
    ∃ F : E → G, ContDiffAt ℝ ∞ F x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ p, (A x p).PosDef ∧ (B x p).PosDef ∧
        (F x).val.1 p = Real.log ((B x p).det.re / (A x p).det.re) := by
  obtain ⟨U,hU,eU⟩ := log_on_positive_compact A hAc hAp hAh hA
  obtain ⟨V,hV,eV⟩ := log_on_positive_compact B hBc hBp hBh hB
  refine ⟨fun x => V x - U x,hV.sub hU,?_⟩
  filter_upwards [eU,eV] with x hu hv
  intro p
  obtain ⟨ha,hu'⟩ := hu p
  obtain ⟨hb,hv'⟩ := hv p
  refine ⟨ha,hb,?_⟩
  change (V x).val.1 p - (U x).val.1 p = _
  rw [hu',hv',Real.log_div (Complex.pos_iff.mp hb.det_pos).1.ne'
    (Complex.pos_iff.mp ha.det_pos).1.ne']

end LeanGeometry.holderGraph
