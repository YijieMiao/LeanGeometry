module

public import MovingMatrix
public import ShiftLogCompact
import all CutoffError

/-!
# Smooth local right hand side for the KAWA shift

The unperturbed and perturbed determinants stay positive on a common
parameter neighborhood. At the base point positivity of the perturbation
comes directly from the chosen scalar solution. The shifted time defect
uses the same delay as that solution.
-/

public section
noncomputable section
namespace KAWA.LocalShift
open Set Filter LeanGeometry KAWA.Cutoff Matrix
open scoped NNReal Topology ContDiff Matrix.Norms.Elementwise ComplexOrder Manifold
open DifferentialGeometry.Analysis.Schauder

set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxSynthPendingDepth 3

variable {n : ℕ} {ι : Type} [Fintype ι] {α : ℝ≥0}
local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "J" => Icc (0 : ℝ) 1
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
local notation "D" => (potentialDomain s e K U (α : ℝ))
variable {S ε : ℝ} {r R : ℝ≥0}
  {g : ℝ → ↥(closedForms n X)} {H : X × ℝ → ℝ}

variable [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

private theorem moving_hermitian (L : EU ≃L[ℝ] V)
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (i : ↥s) (hK : K i ⊆ (e i).val.target) (x : EU)
    (hm : MapsTo L (Metric.closedBall x (r : ℝ)) (K i))
    {χ : EU → ℝ} (hc : ContDiff ℝ ∞ χ) (hb : ∀ z, χ z ∈ J)
    (hs : tsupport χ ⊆ Metric.ball x (r : ℝ))
    (hp : ∀ t ∈ J, IsKahler (g t)) :
    ∀ᶠ a in 𝓝 (0 : EU), ∀ v : ↥D, ∀ p ∈ cylinder x r 1,
      let A := movingMatrix L (e i) g χ a p.time p.space
      A.IsHermitian ∧ (A + movingLevi L (e i) χ a v p.time p.space).IsHermitian := by
  filter_upwards [eventually_coordinate_translation L ho hk i hK x r hm hc hb hs] with a ha
  refine ha.elim fun G hG => ?_
  intro v p hq A
  have ht : p.time ∈ J := by simpa only [NNReal.coe_one] using hq.1
  have he := hG.2 p.space hq.2
  have hA : A.IsHermitian :=
    (metricMatrix_posDef (hp p.time ht) (e i) (hK (hm he.1))).isHermitian
  refine ⟨hA,hA.add ?_⟩
  have hd := he.2.2 α v p.time ht
  exact (congrArg Matrix.IsHermitian hd.2).mp (isHermitian_leviMatrix hd.1)

variable [Nonempty ι]

/-- Lift the *same* delayed scalar forcing and the logarithmic determinant
of the transformed metric on one ball, with joint smoothness in the shift
and the variation at the actual trial solution. -/
theorem exists_moving_rhs (L : EU ≃L[ℝ] V)
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (i : ↥s) (hK : K i ⊆ (e i).val.target) (x : EU)
    (hr : r < R) (hm : MapsTo L (Metric.closedBall x (R : ℝ)) (K i))
    {χ : EU → ℝ} (hc : ContDiff ℝ ∞ χ) (hb : ∀ z, χ z ∈ J)
    (hs : tsupport χ ⊆ Metric.ball x (r : ℝ))
    (ha : 0 < α) (hl : α < 1) (hS : 1 < S) (he : 0 ≤ ε)
    (hg : SmoothMetricFamily g S) (hp : ∀ t ∈ J, IsKahler (g t))
    (hH : SmoothScalarFamily (n := n) H S) (h₀ : ∀ y, H (y,0) = 0)
    (u : ↥D) (hu : ∀ p : ChartPoints s K,
      (metricMatrix (g p.2.val.1) (e p.1) p.2.val.2 +
        chartLevi (fun y => potentialValue u (y,p.2.val.1)) (e p.1) p.2.val.2).PosDef) :
    let P := ↥(cylinder x r 1)
    let G := holderGraph (Prod.fst : P × P → P) Prod.snd
      (fun q => dist q.1 q.2 ^ (α : ℝ))
    ∃ F : EU × ↥D → ↥G, ContDiffAt ℝ ∞ F (0,u) ∧
      ∀ᶠ y in 𝓝 ((0 : EU),u), ∀ p : P,
        let t := p.val.time
        let z := p.val.space
        let A := movingMatrix L (e i) g χ y.1 t z
        let B := A + movingLevi L (e i) χ y.1 y.2 t z
        let q := (e i).val.symm (L (shift χ y.1 z))
        B.PosDef ∧ (F y).val.1 p = Real.log (B.det.re / A.det.re) +
          (rightTimeShift ε (fun t => H (q,t)) t - H (q,t)) := by
  intro P G
  have hm' : MapsTo L (Metric.closedBall x (r : ℝ)) (K i) :=
    hm.mono_left (Metric.closedBall_subset_closedBall hr.le)
  have ht : MapsTo L (Metric.closedBall x (r : ℝ)) (e i).val.target := hm'.mono_right hK
  have hc' : HasCompactSupport χ := (isCompact_closedBall x (r : ℝ)).of_isClosed_subset
    (isClosed_tsupport χ) (hs.trans Metric.ball_subset_closedBall)
  let : CompactSpace P := isCompact_iff_compactSpace.mp (compact_cylinder (x := x) (R := r) (T := 1))
  let A := fun (y : EU × ↥D) (p : P) =>
    movingMatrix L (e i) g χ y.1 p.val.time p.val.space
  let B := fun (y : EU × ↥D) (p : P) => A y p +
    movingLevi L (e i) χ y.1 y.2 p.val.time p.val.space
  let y₀ : EU × ↥D := (0,u)
  have htime (p : P) : p.val.time ∈ J := by simpa only [NNReal.coe_one] using p.property.1
  have hAp (p : P) : (A y₀ p).PosDef := by
    dsimp only [A,y₀]
    rw [movingMatrix_zero]
    exact metricMatrix_posDef (hp _ (htime p)) (e i) (ht p.property.2)
  have hBp (p : P) : (B y₀ p).PosDef := by
    dsimp only [B,A,y₀]
    rw [movingMatrix_zero,movingLevi_zero]
    exact hu ⟨i,⟨(p.val.time,L p.val.space),htime p,hm' p.property.2⟩⟩
  have hfst : Tendsto (Prod.fst : EU × ↥D → EU) (𝓝 y₀) (𝓝 0) :=
    continuousAt_fst.tendsto
  have hh := hfst.eventually (moving_hermitian (α := α) L ho hk i hK x hm' hc hb hs hp)
  have hAh : ∀ᶠ y in 𝓝 y₀, ∀ p, (A y p).IsHermitian :=
    hh.mono fun y hy p => (hy y.2 p.val p.property).1
  have hBh : ∀ᶠ y in 𝓝 y₀, ∀ p, (B y p).IsHermitian :=
    hh.mono fun y hy p => (hy y.2 p.val p.property).2
  have hA (l : Mat →L[ℝ] ℝ) : ∃ T : EU × ↥D → ↥G, ContDiffAt ℝ ∞ T y₀ ∧
      ∀ᶠ y in 𝓝 y₀, ∀ p, (T y).val.1 p = l (A y p) := by
    refine (exists_moved_metric_in_coordinates L (e i) x ht hc hg hS l hl.le).elim fun T hT => ?_
    exact ⟨T ∘ Prod.fst,hT.1.comp y₀ contDiffAt_fst,hfst.eventually hT.2⟩
  have hB (l : Mat →L[ℝ] ℝ) : ∃ T : EU × ↥D → ↥G, ContDiffAt ℝ ∞ T y₀ ∧
      ∀ᶠ y in 𝓝 y₀, ∀ p, (T y).val.1 p = l (B y p) := by
    refine (hA l).elim fun T hT => ?_
    refine (exists_smooth_chart_recovery (e := e) L ha hl ho hk i x hr hm hc hc'
      (l.comp (leviJet L))).elim fun V' hv => ?_
    refine ⟨fun y => T y + V' y.1 y.2,hT.1.add (hv.2.1 u),?_⟩
    filter_upwards [hT.2,hfst.eventually hv.2.2] with y hT' hV
    intro p
    exact (congrArg₂ (· + ·) (hT' p) (hV y.2 p)).trans (map_add l _ _).symm
  refine (holderGraph.exists_shift_log_compact (show 0 < (α : ℝ) from ha)
    A B hAp hBp hAh hBh hA hB).elim fun F hF => ?_
  refine (exists_moved_delay_in_coordinates L (e i) x ht hc hH h₀ hS he hl.le).elim fun D' hD => ?_
  refine ⟨fun y => F y + D' y.1,hF.1.add (hD.1.comp y₀ contDiffAt_fst),?_⟩
  filter_upwards [hF.2,hfst.eventually hD.2] with y hF' hY'
  intro p
  exact ⟨(hF' p).2.1,congrArg₂ (· + ·) (hF' p).2.2 (hY' p)⟩

end KAWA.LocalShift
