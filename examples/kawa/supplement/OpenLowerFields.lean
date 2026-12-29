module

public import OpenCoefficient
public import WeightedSource

/-!
# Lower-order metric fields on a translated closed cylinder

Data used when localizing the equation of a Kähler–Ricci flow in
Tosatti, KAWA lecture notes v5, Theorem 3.11, p. 23. The principal
matrix is calculated from the same metric using the fixed real
coordinate map L. All matrix norms are elementwise. The input set can
include both time faces. Only the spatial first derivative of the
metric appears, and it only needs a supremum bound.
-/

public section
noncomputable section
namespace KAWA.OpenDomain
open Matrix Complex Set KAWA.Cutoff
open scoped Matrix.Norms.Elementwise ComplexOrder NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => Matrix ι ι ℝ

/-- Simultaneous bounds for the actual metric G in real coordinates,
its inverse and its principal matrix. No higher derivative, cutoff,
time extension or analytic estimate is part of the data. -/
structure LowerFields (L : EU ≃L[ℝ] V) (K : Set M) (B : ℝ≥0)
    (S : Set (ParabolicPoint EU)) (G : ℝ → EU → Mat) : Prop where
  posDef : ∀ p ∈ S, (G p.time p.space).PosDef
  norm : ∀ p ∈ S, ‖G p.time p.space‖ ≤ B
  deriv : ∀ p ∈ S, ‖(show SourceLinearMap EU Mat from fderiv ℝ (G p.time) p.space)‖ ≤ B
  lip : LipschitzOnWith B (fun p ↦ G p.time p.space) S
  inv_norm : ∀ p ∈ S, ‖(G p.time p.space)⁻¹‖ ≤ B
  inv_lip : LipschitzOnWith B (fun p ↦ (G p.time p.space)⁻¹) S
  principal_mem : ∀ p ∈ S, complexHeatMatrix L (G p.time p.space) ∈ K
  principal_norm : ∀ p ∈ S, ‖complexHeatMatrix L (G p.time p.space)‖ ≤ B
  principal_lip : LipschitzOnWith B (fun p ↦ complexHeatMatrix L (G p.time p.space)) S

variable {L : EuclideanSpace ℝ ι ≃L[ℝ] (Fin n → ℂ)} {K : Set (Matrix ι ι ℝ)}
  {B : ℝ≥0} {S : Set (ParabolicPoint (EuclideanSpace ℝ ι))}
  {G : ℝ → EuclideanSpace ℝ ι → Matrix (Fin n) (Fin n) ℂ}

/-- Every entry has the common parabolic Lipschitz constant. -/
theorem LowerFields.principal_entries (h : LowerFields L K B S G) (i j : ι) :
    LipschitzOnWith B (fun p ↦ complexHeatMatrix L (G p.time p.space) i j) S := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
  have hd := h.principal_lip.dist_le_mul p hp q hq
  rw [dist_eq_norm] at hd ⊢
  exact (Matrix.norm_apply_le_norm
    (complexHeatMatrix L (G p.time p.space) - complexHeatMatrix L (G q.time q.space))).trans hd

/-- The principal matrix at the freezing point belongs to the same
compact family used throughout the cylinder. -/
theorem LowerFields.principal_center {x : EU} {R T : ℝ≥0}
    (h : LowerFields L K B (cylinder x R T) G) :
    complexHeatMatrix L (G 0 x) ∈ K :=
  h.principal_mem (parabolicPoint 0 x)
    ⟨⟨le_rfl,T.coe_nonneg⟩,Metric.mem_closedBall_self R.coe_nonneg⟩

/-- Restriction to a smaller set and enlargement of the common bound. -/
theorem LowerFields.mono {S' : Set (ParabolicPoint EU)} {B' : ℝ≥0}
    (h : LowerFields L K B S G) (hs : S' ⊆ S) (hb : B ≤ B') : LowerFields L K B' S' G :=
  ⟨fun p hp ↦ h.posDef p (hs hp),fun p hp ↦ (h.norm p (hs hp)).trans (NNReal.coe_le_coe.mpr hb),
    fun p hp ↦ (h.deriv p (hs hp)).trans (NNReal.coe_le_coe.mpr hb),
    (h.lip.mono hs).weaken hb,
    fun p hp ↦ (h.inv_norm p (hs hp)).trans (NNReal.coe_le_coe.mpr hb),
    (h.inv_lip.mono hs).weaken hb,fun p hp ↦ h.principal_mem p (hs hp),
    fun p hp ↦ (h.principal_norm p (hs hp)).trans (NNReal.coe_le_coe.mpr hb),
    (h.principal_lip.mono hs).weaken hb⟩

private theorem translate_lip {F : Type*} [MetricSpace F] {f : ParabolicPoint EU → F}
    {s : ℝ} {S' : Set (ParabolicPoint EU)}
    (h : LipschitzOnWith B f S)
    (hs : MapsTo (fun p ↦ parabolicPoint (s+p.time) p.space) S' S) :
    LipschitzOnWith B (fun p ↦ f (parabolicPoint (s+p.time) p.space)) S' := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
  have ht := h.dist_le_mul _ (hs hp) _ (hs hq)
  rw [dist_parabolicPoint,add_sub_add_left_eq_sub,
    ← dist_parabolicPoint p.time q.time,parabolicPoint_time_space,parabolicPoint_time_space] at ht
  exact ht

/-- Every admissible translation retains exactly the original bound.
The time interval is closed and the outer lifespan may be infinite. -/
theorem LowerFields.on_shifted_cylinder {o x : EU} {r ε s : ℝ} {τ : ℝ≥0∞} {R T : ℝ≥0}
    (h : LowerFields L K B (parabolicCylinder {t : ℝ | ε ≤ t ∧ ENNReal.ofReal t < τ}
      (Metric.closedBall o r)) G)
    (hx : Metric.closedBall x (R : ℝ) ⊆ Metric.closedBall o r)
    (hs : ε ≤ s) (ht : ENNReal.ofReal (s+T) < τ) :
    LowerFields L K B (cylinder x R T) (fun t ↦ G (s+t)) := by
  let Q := parabolicCylinder {t : ℝ | ε ≤ t ∧ ENNReal.ofReal t < τ} (Metric.closedBall o r)
  let P := fun p : ParabolicPoint EU ↦ parabolicPoint (s+p.time) p.space
  have hm : MapsTo P (cylinder x R T) Q := by
    intro p hp
    exact ⟨⟨hs.trans (le_add_of_nonneg_right hp.1.1),
      (ENNReal.ofReal_mono (add_le_add_right hp.1.2 s)).trans_lt ht⟩,hx hp.2⟩
  exact ⟨fun p hp ↦ h.posDef (P p) (hm hp),fun p hp ↦ h.norm (P p) (hm hp),
    fun p hp ↦ h.deriv (P p) (hm hp),translate_lip (s := s) h.lip hm,fun p hp ↦ h.inv_norm (P p) (hm hp),
    translate_lip (s := s) h.inv_lip hm,fun p hp ↦ h.principal_mem (P p) (hm hp),
    fun p hp ↦ h.principal_norm (P p) (hm hp),translate_lip (s := s) h.principal_lip hm⟩

end KAWA.OpenDomain
