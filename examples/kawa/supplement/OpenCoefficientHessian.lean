module

public import OpenCoefficient
public import UniformFreezeCompact
import all LeanGeometry.KahlerRicciFlow.FlowClass
import Mathlib.Tactic.Linarith

/-!
# Weighted real Hessian estimate on interior chart cylinders

For the interior estimates in Tosatti, KAWA, Theorem 3.11, p. 23, write
the solution of the metric system on a translated time interval as G.
The product t G has zero initial values and satisfies the same principal
equation with right side G plus t times the quadratic source. We apply
the compact-family estimate uniformly at all spatial centres and
admissible starting times. This step retains the lower-jet and source
Hölder bounds on the larger cylinder.
-/

public section
noncomputable section
namespace KAWA.OpenDomain
open Matrix Complex Set Filter KAWA.Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean

set_option maxHeartbeats 1500000

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => Matrix ι ι ℝ

/-- The full real spatial Hessian, weighted by elapsed time. -/
@[expose] def elapsedHessian {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → E → F) (p : ParabolicPoint E) :
    E →L[ℝ] E →L[ℝ] F :=
  p.time • fderiv ℝ (fderiv ℝ (g p.time)) p.space

private theorem weight_hessian {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (t : ℝ) {g : EU → F} {x : EU} (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (fderiv ℝ (fun y ↦ t • g y)) x = t • fderiv ℝ (fderiv ℝ g) x := by
  ext u v
  have h := congrArg (fun B ↦ B ![u,v])
    (iteratedFDeriv_const_smul_apply (i := 2) (a := t) hg)
  simpa only [iteratedFDeriv_two_apply, _root_.smul_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] using! h

private theorem weight_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T t : ℝ} {w : ℝ → EU → F} {x : EU} {A : M} {f : F}
    (hs : ContDiffAt ℝ 2 (w t) x)
    (ht : HasDerivWithinAt (fun z ↦ w z x)
      (matrixLap A (fderiv ℝ (fderiv ℝ (w t)) x) + f) (Icc 0 T) t) :
    HasDerivWithinAt (fun z ↦ z • w z x)
      (matrixLap A (fderiv ℝ (fderiv ℝ (fun y ↦ t • w t y)) x) +
        (t • f + w t x)) (Icc 0 T) t := by
  have h := (hasDerivAt_id t).hasDerivWithinAt.smul ht
  rw [weight_hessian t hs]
  have he (B : EU →L[ℝ] EU →L[ℝ] F) : matrixLap A (t • B) = t • matrixLap A B := by
    simp only [matrixLap, Finset.smul_sum, _root_.smul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
  rw [he, ← add_assoc, ← smul_add]
  rw [id_eq, one_smul] at h
  exact h

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
  {b w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {τ : ℝ≥0∞}

/-- The weighted metric equation on a translated closed interval.
Both endpoint derivatives are taken within that interval. -/
theorem IsKahlerRicciFlowOn.weighted_metric_equation (hw : IsKahlerRicciFlowOn w₀ w τ)
    (e : Chart n X) (L : EU ≃L[ℝ] V) {x : EU} (hx : L x ∈ e.val.target)
    {s T t : ℝ} (hs : 0 ≤ s) (hT : ENNReal.ofReal (s + T) < τ) (ht : t ∈ Icc 0 T) :
    let g := fun z ↦ metricMatrix (w (s + z)) e
    let G := fun z ↦ g z ∘ L
    let u := fun z y ↦ z • G z y
    let f := t • metricHeatSource (G t x) (fderiv ℝ (g t) (L x)) + G t x
    HasDerivWithinAt (fun z ↦ u z x)
      (matrixLap (complexHeatMatrix L (G t x)) (fderiv ℝ (fderiv ℝ (u t)) x) + f)
      (Icc 0 T) t := by
  intro g G u f
  have hst : 0 ≤ s + T := add_nonneg hs (ht.1.trans ht.2)
  obtain ⟨S,hS,hτ⟩ := KAWA.IsKahlerRicciFlowOn.finite_interval hst hT
  have hmap : MapsTo (fun z ↦ s + z) (Icc 0 T) (Ico 0 S) :=
    fun _ hz ↦ ⟨add_nonneg hs hz.1, (add_le_add_right hz.2 s).trans_lt hS.2⟩
  have hd := (hw S (hst.trans_lt hS.2) hτ).hasDerivWithinAt_metricMatrix_heat (hmap ht) e L hx
  have htime : HasDerivWithinAt (fun z ↦ s + z) 1 (Icc 0 T) t :=
    ((hasDerivAt_id t).const_add s).hasDerivWithinAt
  have h := hd.scomp t htime hmap
  rw [one_smul] at h
  have hg : ContDiffAt ℝ 2 (g t) (L x) := (metricMatrix_smooth _ e hx).of_le (by simp)
  exact weight_derivative (w := G) (hg.comp x L.contDiff.contDiffAt) h

variable [DecidableEq ι] [Nonempty ι] {α R₀ : ℝ≥0} {r : ℝ}

/-- Common small cylinders for the weighted metric Hessian. The two
large-cylinder bounds apply only to the lower jets and the explicit
source. The coefficients may vary across the entire compact family. -/
theorem exists_weighted_radius (K : Set M) (hc : IsCompact K)
    (hK : ∀ A ∈ K, A.PosDef) (ha : 0 < α) (hl : α < 1) (D : ℝ≥0)
    (hR₀ : 0 < R₀) :
    ∃ R : ℝ≥0, 0 < R ∧ R < R₀ ∧ ∃ H : ℝ≥0,
      ∀ (e : Chart n X) (L : EU ≃L[ℝ] V) (o : EU) (r : ℝ),
      MapsTo L (Metric.closedBall o r) e.val.target →
      ∀ (a : ↥(closedForms n X)) (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)),
      IsKahlerRicciFlowOn a w τ →
      let A := fun p : ParabolicPoint EU ↦ complexHeatMatrix L (metricMatrix (w p.time) e (L p.space))
      ∀ ε : ℝ, 0 ≤ ε →
      MapsTo A (parabolicCylinder {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ}
        (Metric.closedBall o r)) K →
      LipschitzOnWith D A (parabolicCylinder {t : ℝ | ε ≤ t ∧ ENNReal.ofReal t < τ}
        (Metric.closedBall o r)) →
      ∀ (x : EU) (s : ℝ) (T : ℝ≥0), Metric.closedBall x (R : ℝ) ⊆ Metric.closedBall o r →
      ε ≤ s → 0 < T → T ≤ R^2 → ENNReal.ofReal (s + T) < τ →
      let g := fun t ↦ metricMatrix (w (s + t)) e
      let G := fun t ↦ g t ∘ L
      let u := fun t y ↦ t • G t y
      let f := fun t y ↦ t • metricHeatSource (G t y) (fderiv ℝ (g t) (L y)) + G t y
      ∀ C : ℝ≥0, Controlled α C (cylinder x R T) (lower u) →
        Controlled α C (cylinder x R T) (fun p ↦ f p.time p.space) →
        Controlled α (H * C) (cylinder x (R / 2) T)
          (elapsedHessian G) := by
  obtain ⟨R,hR,hRR,H,hH⟩ := exists_compact_hessian_radius K hc hK ha hl D hR₀
  refine ⟨R,hR,hRR,H,?_⟩
  intro e L o r hm a τ w hw A ε hε hA hD x s T hx hs ht ht' hτ g G u f C hu hf
  obtain ⟨h₀,hp,hp'⟩ := principal_on_shifted_cylinder A hK hA hD hε hs hτ hx
  have hg (t : ℝ) (y : EU) (hy : y ∈ Metric.closedBall x (R : ℝ)) :
      ContDiffAt ℝ 2 (G t) y := by
    have h : ContDiffAt ℝ 2 (g t) (L y) := (metricMatrix_smooth _ e (hm (hx hy))).of_le (by simp)
    exact h.comp y L.contDiff.contDiffAt
  have h := hH x T ht ht' (fun t y ↦ A (parabolicPoint (s + t) y)) h₀ hp hp' C u f
    (fun y _ ↦ zero_smul _ _) hu hf (fun p h ↦ ⟨(hg p.time p.space h.2).const_smul p.time,
      hw.weighted_metric_equation e L (hm (hx h.2)) (hε.trans hs) hτ h.1⟩)
  have he (p : ParabolicPoint EU) (hp : p ∈ cylinder x (R / 2) T) :
      fderiv ℝ (fderiv ℝ (u p.time)) p.space =
        elapsedHessian G p :=
    weight_hessian _ (hg _ _ (Metric.closedBall_subset_closedBall
      (NNReal.coe_le_coe.mpr (half_le_self (bot_le : (0 : ℝ≥0) ≤ R))) hp.2))
  refine ⟨fun p hp ↦ ?_,?_⟩
  · rw [← he p hp]
    exact h.1 p hp
  have hh := h.2
  exact (show (cylinder x (R / 2) T).domRestrict (fun p ↦ fderiv ℝ (fderiv ℝ (u p.time)) p.space) =
    (cylinder x (R / 2) T).domRestrict (elapsedHessian G) by
    exact funext fun p ↦ he p p.property) ▸ hh

/-- The comparison condition fixes a radius and an estimate, simultaneously
for all translated cylinders fitting into the chart. For positive delay
the choice precedes the initial metric. At delay zero the choice can
depend on the initial metric. The only remaining analytic inputs here
are the weighted lower jets and the explicit first-order source. -/
theorem weighted_hessian_of_comparison [SigmaCompactSpace X] (hb : IsKahler b)
    {U : Set X} (hu : IsOpen U) (e : Chart n X) (L : EU ≃L[ℝ] V) (o : EU)
    {R' : ℝ} (hr : r < R') (hs : MapsTo L (Metric.closedBall o R') e.val.target)
    (hin : ∀ y ∈ Metric.closedBall o R', e.val.symm (L y) ∈ U)
    {N : ℝ} (hN : 0 < N) (ha : 0 < α) (hl : α < 1) (hR₀ : 0 < R₀) :
    let estimate := fun (a : ↥(closedForms n X)) (ε : ℝ) (R H : ℝ≥0) ↦
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn a w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ (x : EU) (s : ℝ) (T : ℝ≥0), Metric.closedBall x (R : ℝ) ⊆ Metric.closedBall o r →
      ε ≤ s → 0 < T → T ≤ R^2 → ENNReal.ofReal (s + T) < τ →
      let g := fun t ↦ metricMatrix (w (s + t)) e
      let G := fun t ↦ g t ∘ L
      let u := fun t y ↦ t • G t y
      let f := fun t y ↦ t • metricHeatSource (G t y) (fderiv ℝ (g t) (L y)) + G t y
      ∀ C : ℝ≥0, Controlled α C (cylinder x R T) (lower u) →
        Controlled α C (cylinder x R T) (fun p ↦ f p.time p.space) →
        Controlled α (H * C) (cylinder x (R / 2) T) (elapsedHessian G)
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ≥0, 0 < R ∧ R < R₀ ∧ ∃ H : ℝ≥0,
      ∀ a : ↥(closedForms n X), IsKahler a → estimate a ε R H) ∧
    (∀ a : ↥(closedForms n X), IsKahler a →
      ∃ R : ℝ≥0, 0 < R ∧ R < R₀ ∧ ∃ H : ℝ≥0, estimate a 0 R H) := by
  intro estimate
  obtain ⟨K,hc,hK,D,hD⟩ := principal_parabolic_of_comparison hb hu e L o hr hs hin hN
  have hm := hs.mono_left (Metric.closedBall_subset_closedBall hr.le)
  constructor
  · intro ε hε
    obtain ⟨R,hR,hRR,H,hH⟩ := exists_weighted_radius (X := X) (n := n) K hc hK ha hl (D ε) hR₀
    refine ⟨R,hR,hRR,H,?_⟩
    intro a h₀ τ w hw hcomp
    obtain ⟨_,h⟩ := hD a h₀
    obtain ⟨hm',_,he⟩ := h τ w hw hcomp
    exact hH e L o r hm a τ w hw ε hε.le hm' (he ε hε).2
  intro a h₀
  obtain ⟨D₀,h⟩ := hD a h₀
  obtain ⟨R,hR,hRR,H,hH⟩ := exists_weighted_radius (X := X) (n := n) K hc hK ha hl D₀ hR₀
  refine ⟨R,hR,hRR,H,?_⟩
  intro τ w hw hcomp
  obtain ⟨hm',he,_⟩ := h τ w hw hcomp
  exact hH e L o r hm a τ w hw 0 le_rfl hm' he.2

/-- Evaluate the weighted estimate at any positive elapsed time to bound
the unweighted real Hessian in arbitrary spatial directions. -/
theorem hessian_apply_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → E → F}
    {Q : Set (ParabolicPoint E)} {C : ℝ≥0} (h : Controlled α C Q (elapsedHessian G))
    {t : ℝ} {x : E} (hp : parabolicPoint t x ∈ Q) (ht : 0 < t) (v u : E) :
    ‖fderiv ℝ (fderiv ℝ (G t)) x v u‖ ≤ (C : ℝ) / t * ‖v‖ * ‖u‖ := by
  have hb := h.1 _ hp
  simp only [elapsedHessian,parabolicPoint_time,parabolicPoint_space,norm_smul,
    Real.norm_eq_abs,abs_of_pos ht] at hb
  let D := fderiv ℝ (fderiv ℝ (G t)) x
  have hd : ‖D‖ ≤ C / t := (le_div_iff₀' ht).mpr hb
  exact ((D v).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right ((D.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) (norm_nonneg _))

end KAWA.OpenDomain
