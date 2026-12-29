module

public import GraphParametrix
public import GlobalDefects
public import ChartResponse

/-!
# Reduction to a spatial cutoff extension estimate

The remaining analytic input for linear existence has no metric or
equation. It asks for a bounded extension of a spatially localized
function on the first half of a short time interval.
-/

public section
noncomputable section
namespace KAWA
open Set Filter Cutoff LeanGeometry
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal Matrix.Norms.Elementwise Topology Manifold ContDiff Classical

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 3200000

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {S : ℝ} {w : ℝ → ↥(closedForms n X)} {s : Finset X}
  {K U : X → Set (Fin n → ℂ)} {e : X → Chart n X} {α : ℝ≥0}

local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "G" => (chartForcing s e K (α : ℝ))


variable [DecidableEq ι] [Nonempty ι] [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ,(Fin n → ℂ)) ω X]
local notation "D" => (potentialDomain s e K U (α : ℝ))
local notation "P" => ChartPoints s K
local notation "π" => (chartPoint (s := s) (K := K) e)

/-- For a smooth metric path the finite cover, error budget, local
solutions, time continuation and two operator bounds reduce to one
extension estimate on localized scalar functions. -/
theorem SmoothMetricFamily.exists_heat_equiv_of_extension (L : EU ≃L[ℝ] V)
    (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (ha : 0 < α) (hl : α < 1)
    (hlift : ∀ (a : Chart n X) (z : EU) (r b τ : ℝ≥0),
      0 < r → r < b → b ≤ 1 → 0 < τ → τ ≤ 1 →
      MapsTo L (Metric.closedBall z (b : ℝ)) a.val.target →
      ∀ χ : EU → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Metric.ball z (r : ℝ) →
      ∀ H B : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ F : ℝ≥0, ∀ u : ℝ → EU → ℝ, u 0 = 0 →
        IsParabolicC2On (cylinder z b τ) u →
        eParabolicC2HolderGaugeOn α (cylinder z b τ) u ≤ ↑(H * F) →
        Controlled α (B * F) (cylinder z r τ) (lower u) →
        ∃ v : ↥D, ‖v‖ ≤ C * F ∧
        (∀ t ∈ Icc (0 : ℝ) (↑(τ/2 : ℝ≥0) : ℝ), ∀ x ∈ a.val.source,
          potentialValue v (x,t) = χ (L.symm (a.val x)) * u t (L.symm (a.val x))) ∧
        ∀ t ∈ Icc (0 : ℝ) (↑(τ/2 : ℝ≥0) : ℝ), ∀ x ∉ a.val.source, potentialValue v (x,t) = 0) :
    ∃ F : ↥D ≃L[ℝ] ↥G, ∀ u (p : P), (F u).val.1 (π p) =
      chartHeat (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p := by
  apply hw.exists_heat_equiv_of_short_cutoffs hS hp hK hc ho hk
    (show (0 : ℝ) < α from ha) (show (α : ℝ) < 1 from hl)
  intro a
  let W := fun _ : ℝ ↦ w a.val
  have hw' : SmoothMetricFamily W S := by
    intro j t z _ hz
    exact ⟨fun p ↦ metricMatrix (w a.val) j p.2,
      (metricMatrix_smooth (w a.val) j hz).comp (f := Prod.snd) (t,z) contDiffAt_snd,
      EventuallyEq.rfl⟩
  have hp' : ∀ t ∈ J, IsKahler (W t) := fun _ _ ↦ hp _ a.property
  obtain ⟨i,c,b,r,hb,q,ρ,χ,_,_,hsum,_,hχ,H,h⟩ :=
    exists_global_chart_defects L hc hK hw' hS hp' ha hl
  obtain ⟨ε,R,_,_,hr,_,hR,τ,hτ,hτ1,_,hsol⟩ := h 1 zero_lt_one
  have hm (j : ↥q) : MapsTo L (Metric.closedBall (c j) (b j : ℝ))
      (e (i j)).val.target := by
    obtain ⟨_,_,_,_,_,_,hj⟩ := hb j
    exact mapsTo_iff_image_subset.mpr (hj.trans (hK _).2)
  choose C hC hv using fun j : ↥q ↦ hlift (e (i j)) (c j) (r j) (b j) τ
    (hb j).2.2.2.1 (hb j).2.2.2.2.1 (hb j).2.2.2.2.2.1 hτ hτ1 (hm j)
    (χ j) (hχ j).1 (hχ j).2.1 H ε
  let δ := τ / 2
  have hd : 0 < δ := half_pos hτ
  have hd' : δ ≤ τ := half_le_self (by positivity)
  refine ⟨δ,q,ρ,C,R,hd,hsum,hC,hr,hR,fun j f ↦ ?_⟩
  refine (hsol τ le_rfl f).elim fun u hu ↦ hu.elim fun d hu' ↦ ?_
  have hj := hu' j
  refine (hv j ‖f‖₊ (u j) hj.1 hj.2.1 hj.2.2.2.1 hj.2.2.2.2.1).elim fun v hv' ↦
    ⟨v,-d j,hv'.1,(norm_neg _).le.trans hj.2.2.2.2.2.1,fun p ht ↦ ?_⟩
  have hsp : tsupport (χ j) ⊆ Metric.closedBall (c j) (b j : ℝ) :=
    (hχ j).2.1.trans (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (show (r j : ℝ) ≤ b j from (hb j).2.2.2.2.1.le)))
  have hc₂ : IsParabolicC2On (cylinder (c j) (b j) δ) (u j) := by
    have hsub := cylinder_mono (x := c j) (r := b j) le_rfl hd'
    exact ⟨fun p hp ↦ hj.2.1.1 p (hsub hp),fun p hp ↦ hj.2.1.2 p (hsub hp)⟩
  have he := chartHeat_eq_cutoffHeatValue L (e (i j)) hc hK ho hk hp' hd
    (hd'.trans hτ1) (hm j) hsp hc₂ v hv'.2.1 hv'.2.2 p ht
  have hy := hj.2.2.2.2.2.2.2 (π p).1 (π p).2
    (ht.trans (show (δ : ℝ) ≤ τ from hd'))
  exact he.trans (hy.trans (sub_neg_eq_add _ _).symm)

end KAWA
