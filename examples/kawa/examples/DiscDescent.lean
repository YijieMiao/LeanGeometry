module

public import SpaceForm
public import DiscSchwarz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Descent of the Poincaré metric to compact disk quotients

KAWA Example 3.14. The quotient atlas has transition germs given by
disk automorphisms. The Schwarz–Pick equality proves the required
change of density law. This yields the descended form and its Ricci form.
-/

public section
noncomputable section
namespace KAWA
open Set Filter Metric
open scoped Topology Manifold ContDiff

local notation "D" => ball (0 : ℂ) 1
local notation "V" => (Fin 1 → ℂ)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X]
  [IsManifold 𝓘(ℂ, V) ω X]

private theorem disk_jacobian (e f : Chart 1 X) (z : V)
    (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source)
    {g : ℂ → ℂ} (hg : DifferentiableAt ℂ g (z 0))
    (he : (fun w ↦ f.val (e.val.symm w) 0) =ᶠ[𝓝 z] (fun w ↦ g (w 0))) :
    chartJac e f z = deriv g (z 0) := by
  let p : V →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  have hd := (chart_change_contDiffAt e f hz hx).differentiableAt (by simp)
  have hl := (p.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  have hr := (hg.hasDerivAt.comp_hasFDerivAt_of_eq z p.hasFDerivAt rfl).fderiv
  have h : p ∘ (f.val ∘ e.val.symm) =ᶠ[𝓝 z] g ∘ p := he
  have heq := h.fderiv_eq (𝕜 := ℂ)
  rw [hl, hr] at heq
  have he' := DFunLike.congr_fun heq (Pi.single 0 1)
  rw [curve_chartJac]
  simpa [p] using he'

private theorem disk_positive {a : ℂ} (ha : ‖a‖ < 1) : 0 < 1 - ‖a‖ ^ 2 := by
  nlinarith [norm_nonneg a]

private theorem disk_change
    (hU : ∀ (e : Chart 1 X) z, z ∈ e.val.target → ‖z 0‖ < 1)
    (ht : ∀ (e f : Chart 1 X) z, z ∈ e.val.target → e.val.symm z ∈ f.val.source →
      ∃ g h : ℂ → ℂ, DifferentiableOn ℂ g D ∧ DifferentiableOn ℂ h D ∧
        MapsTo g D D ∧ MapsTo h D D ∧ LeftInvOn h g D ∧
        (fun w ↦ f.val (e.val.symm w) 0) =ᶠ[𝓝 z] (fun w ↦ g (w 0)))
    (e f : Chart 1 X) (z : V)
    (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) :
    (1 - ‖z 0‖ ^ 2)⁻¹ ^ 2 = Complex.normSq (chartJac e f z) *
      (1 - ‖f.val (e.val.symm z) 0‖ ^ 2)⁻¹ ^ 2 := by
  obtain ⟨g,h,hg,hh,hgm,hhm,hi,he⟩ := ht e f z hz hx
  have ha : z 0 ∈ D := by simpa using hU e z hz
  have hb : ‖g (z 0)‖ < 1 := by simpa using hgm ha
  have hp := disk_positive (hU e z hz)
  have hq := disk_positive hb
  have he' : f.val (e.val.symm z) 0 = g (z 0) := he.eq_of_nhds
  have hder := disk_jacobian e f z hz hx (hg.differentiableAt (isOpen_ball.mem_nhds ha)) he
  have hd := disc_schwarz_pick hg hh hgm hhm hi ha
  rw [hder, Complex.normSq_eq_norm_sq, he', (eq_div_iff hp.ne').mpr hd]
  field_simp

private def disk_density (X : Type*) [TopologicalSpace X] [ChartedSpace V X] :
    Chart 1 X → V → ℝ := by
  classical
  exact fun e z ↦ if z ∈ e.val.target then (1 - ‖z 0‖ ^ 2)⁻¹ ^ 2 else 0

omit [IsManifold 𝓘(ℂ, V) ω X] in
private theorem disk_density_apply (e : Chart 1 X) {z : V} (hz : z ∈ e.val.target) :
    disk_density X e z = (1 - ‖z 0‖ ^ 2)⁻¹ ^ 2 := by
  simp only [disk_density, ite_eq_left hz]

private def disk_volume
    (hU : ∀ (e : Chart 1 X) z, z ∈ e.val.target → ‖z 0‖ < 1)
    (ht : ∀ (e f : Chart 1 X) z, z ∈ e.val.target → e.val.symm z ∈ f.val.source →
      ∃ g h : ℂ → ℂ, DifferentiableOn ℂ g D ∧ DifferentiableOn ℂ h D ∧
        MapsTo g D D ∧ MapsTo h D D ∧ LeftInvOn h g D ∧
        (fun w ↦ f.val (e.val.symm w) 0) =ᶠ[𝓝 z] (fun w ↦ g (w 0))) : PositiveVolume 1 X where
  density := disk_density X
  off e z hz := by simp only [disk_density, ite_eq_right hz]
  positive e z hz := by
    rw [disk_density_apply e hz]
    exact pow_pos (inv_pos.mpr (disk_positive (hU e z hz))) _
  smooth e z hz := by
    have he : disk_density X e =ᶠ[𝓝 z] (fun w ↦ (1 - ‖w 0‖ ^ 2)⁻¹ ^ 2) :=
      (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ disk_density_apply e hy
    exact (((contDiffAt_const.sub (curve_norm_sq_smooth z)).inv
      (disk_positive (hU e z hz)).ne').pow 2).congr_of_eventuallyEq he
  change e f z hz hx := by
    rw [disk_density_apply e hz, disk_density_apply f (f.val.map_source hx)]
    exact disk_change hU ht e f z hz hx

variable [T2Space X] [CompactSpace X]

/-- The disk potential −log(1−|z|²) defines a Kähler metric of
Ricci form −2ω on every compact curve with disk automorphism charts. -/
theorem exists_disc_metric
    (hU : ∀ (e : Chart 1 X) z, z ∈ e.val.target → ‖z 0‖ < 1)
    (ht : ∀ (e f : Chart 1 X) z, z ∈ e.val.target → e.val.symm z ∈ f.val.source →
      ∃ g h : ℂ → ℂ, DifferentiableOn ℂ g D ∧ DifferentiableOn ℂ h D ∧
        MapsTo g D D ∧ MapsTo h D D ∧ LeftInvOn h g D ∧
        (fun w ↦ f.val (e.val.symm w) 0) =ᶠ[𝓝 z] (fun w ↦ g (w 0))) :
    ∃ (b : ↥(closedForms 1 X)) (hb : IsKahler b),
      (∀ (e : Chart 1 X) z, z ∈ e.val.target →
        b.val e z = -localDDC (fun y : V ↦ Real.log (1 - ‖y 0‖ ^ 2)) z) ∧
      (∀ (e : Chart 1 X) z, z ∈ e.val.target →
        metricMatrix b e z 0 0 = (((1 - ‖z 0‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ)) ∧
      ricciForm b hb = (-2 : ℝ) • b := by
  let Ω := disk_volume hU ht
  have hρ (e : Chart 1 X) (z : V) (hz : z ∈ e.val.target) :
      Ω.density e z = (1 - ‖z 0‖ ^ 2)⁻¹ ^ 2 := disk_density_apply e hz
  obtain ⟨he,hm,hb,_,hr⟩ := curve_space_form (-1) (by norm_num) Ω
    (fun e z hz ↦ by simpa only [neg_one_mul, ← sub_eq_add_neg] using disk_positive (hU e z hz))
    (fun e z hz ↦ by simpa only [neg_one_mul, ← sub_eq_add_neg] using hρ e z hz)
  refine ⟨_,hb,?_,?_,?_⟩
  · intro e z hz
    simpa only [neg_one_mul, ← sub_eq_add_neg, neg_one_smul] using he e z hz
  · intro e z hz
    rw [hm e z hz, hρ e z hz]
  simpa only [mul_neg_one] using hr

end KAWA
