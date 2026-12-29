module

public import MoveBackground
public import LeanGeometry.KahlerRicciFlow.HeatRegularity
public import LeanGeometry.Analysis.PDE.HolderShift
import all LeanGeometry.KahlerRicciFlow.HeatRegularity

/-!
# Moving the trial metric and its delayed residual

The source at delay ε is H(t-ε) extended by zero up to ε, minus H(t).
Initial vanishing suffices, even when higher time jets do not vanish.
Only derivatives in the spatial parameter are taken.
-/

public section
namespace KAWA.LocalShift
open Set Filter LeanGeometry Cutoff
open scoped ContDiff Topology NNReal Matrix.Norms.Elementwise

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 440000
set_option synthInstance.maxSize 1024

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {S ε : ℝ} {R α : ℝ≥0}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "J" => Icc (0 : ℝ) 1

omit [FiniteDimensional ℝ E] in
private theorem change_frame (L : E ≃L[ℝ] V) {H : V × ℝ → ℝ} {W : Set V}
    (h : ContDiffOn ℝ ∞ H (W ×ˢ J)) :
    ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ H (L p.1,p.2)) ((L ⁻¹' W) ×ˢ J) :=
  h.comp (f := fun p : E × ℝ ↦ (L p.1,p.2))
    ((L.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun _ hp ↦ ⟨hp.1,hp.2⟩

/-- Smooth graph lift for any real linear observation of the moving
background. Real and imaginary parts of arbitrary entries are included. -/
theorem exists_moved_metric_in_coordinates (L : E ≃L[ℝ] V) (e : Chart n X) (x : E)
    (hx : MapsTo L (Metric.closedBall x (R : ℝ)) e.val.target)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) {g : ℝ → ↥(closedForms n X)}
    (hg : SmoothMetricFamily g S) (hS : 1 < S) (l : M →L[ℝ] ℝ) (hl : α ≤ 1) :
    let P := ↥(cylinder x R 1)
    ∃ A : E → ↥(holderGraph (Prod.fst : P × P → P) Prod.snd
      (fun q ↦ dist q.1 q.2 ^ (α : ℝ))),
      ContDiffAt ℝ ∞ A 0 ∧ ∀ᶠ a in 𝓝 0, ∀ p : P,
        (A a).val.1 p = l (metricMatrix (g p.val.time) e (L (shift χ a p.val.space))) := by
  have ht : J ⊆ Ico (0 : ℝ) S := fun _ h ↦ ⟨h.1,h.2.trans_lt hS⟩
  have hm := (hg e).comp (l.contDiff (n := ∞))
  have h := change_frame L (from_extension hm ht Subset.rfl)
  exact exists_smooth_background x R (e.val.open_target.preimage L.continuous) hx hχ h LipschitzWith.id
    (mapsTo_id _) hl

/-- Smooth graph lift of the actual difference of the delayed and
undelayed right-hand sides for the same chart and cutoff. -/
theorem exists_moved_delay_in_coordinates (L : E ≃L[ℝ] V) (e : Chart n X) (x : E)
    (hx : MapsTo L (Metric.closedBall x (R : ℝ)) e.val.target)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) {H : X × ℝ → ℝ}
    (hH : SmoothScalarFamily (n := n) H S) (h0 : ∀ y, H (y,0) = 0)
    (hS : 1 < S) (hε : 0 ≤ ε) (hl : α ≤ 1) :
    let P := ↥(cylinder x R 1)
    ∃ F : E → ↥(holderGraph (Prod.fst : P × P → P) Prod.snd
      (fun q ↦ dist q.1 q.2 ^ (α : ℝ))),
      ContDiffAt ℝ ∞ F 0 ∧ ∀ᶠ a in 𝓝 0, ∀ p : P,
        let y := e.val.symm (L (shift χ a p.val.space))
        (F a).val.1 p = rightTimeShift ε (fun t ↦ H (y,t)) p.val.time - H (y,p.val.time) := by
  have ht : J ⊆ Ico (0 : ℝ) S := fun _ h ↦ ⟨h.1,h.2.trans_lt hS⟩
  have h := change_frame L (from_extension (hH e) ht Subset.rfl)
  let τ := fun t ↦ max (t - ε) 0
  have hτ : LipschitzWith 1 τ := by
    apply LipschitzWith.of_dist_le_mul
    intro t u
    simpa only [Real.dist_eq,τ,NNReal.coe_one,one_mul,sub_sub_sub_cancel_right] using
      abs_max_sub_max_le_abs (t-ε) (u-ε) 0
  have hm : MapsTo τ J J := fun _ hu ↦
    ⟨le_max_right _ _,max_le ((sub_le_self _ hε).trans hu.2) zero_le_one⟩
  obtain ⟨f,hf,ef⟩ := exists_smooth_background x R (e.val.open_target.preimage L.continuous) hx hχ h hτ hm hl
  obtain ⟨g,hg,eg⟩ := exists_smooth_background x R (e.val.open_target.preimage L.continuous) hx hχ h
    LipschitzWith.id (mapsTo_id _) hl
  refine ⟨f - g,hf.sub hg,?_⟩
  filter_upwards [ef,eg] with a ha ha'
  intro p y
  change (f a).val.1 p - (g a).val.1 p = _
  rw [ha,ha',rightTimeShift_clamp (f := fun t ↦ H (y,t)) (h0 y)]
  rfl

end KAWA.LocalShift
