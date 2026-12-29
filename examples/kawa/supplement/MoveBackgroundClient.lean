module

public import MoveBackgroundTrial
import Mathlib.Util.AssertNoSorry

/-!
# Closed-slab clients for displaced trial coefficients
-/

public section
namespace KAWA.MoveBackgroundClient
open Set Filter LeanGeometry KAWA.LocalShift KAWA.Cutoff
open scoped Topology NNReal ContDiff Matrix.Norms.Elementwise

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 440000
set_option synthInstance.maxSize 1024

variable {R α : ℝ≥0}
section Compact

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ E]
    {U : Set E} {K V : Set Y} {P : Type*} [MetricSpace P]

example {F : E × Y → ℝ} (hU : IsOpen U) (hu : (0 : E) ∈ U) (hV : UniqueDiffOn ℝ V)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ V)) (hK : IsCompact K) (hv : Convex ℝ K)
    (hs : K ⊆ V) (τ : P → Y) (hτ : LipschitzWith 1 τ) (hm : ∀ p, τ p ∈ K)
    (hl : α ≤ 1) :
    ∃ g : E → ↥(holderGraph (Prod.fst : P × P → P) Prod.snd
      (fun q ↦ dist q.1 q.2 ^ (α : ℝ))),
      ContDiffAt ℝ ∞ g 0 ∧ ∀ᶠ a in 𝓝 0, ∀ p, (g a).val.1 p = F (a,τ p) :=
  exists_smooth_graph_of_compact hU hu hV hF hK hv hs τ hτ hm hl

local notation "J" => Icc (0 : ℝ) 1

example (x : E) (R : ℝ≥0) {W : Set E} (ho : IsOpen W)
    (hw : Metric.closedBall x (R : ℝ) ⊆ W)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) {H : E × ℝ → ℝ}
    (hH : ContDiffOn ℝ ∞ H (W ×ˢ J)) {τ : ℝ → ℝ} (hτ : LipschitzWith 1 τ)
    (hm : MapsTo τ J J) (hl : α ≤ 1) :
    let Q := ↥(cylinder x R 1)
    ∃ g : E → ↥(holderGraph (Prod.fst : Q × Q → Q) Prod.snd
      (fun q ↦ dist q.1 q.2 ^ (α : ℝ))),
      ContDiffAt ℝ ∞ g 0 ∧ ∀ᶠ a in 𝓝 0, ∀ p : Q,
        (g a).val.1 p = H (shift χ a p.val.space,τ p.val.time) :=
  exists_smooth_background x R ho hw hχ hH hτ hm hl

example (x : E) (R : ℝ≥0) {W : Set E} (ho : IsOpen W)
    (hw : Metric.closedBall x (R : ℝ) ⊆ W)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) {H : E × ℝ → ℝ} {S : ℝ} (hS : 1 < S)
    (hH : ContDiffOn ℝ ∞ H (W ×ˢ Ico 0 S)) {τ : ℝ → ℝ} (hτ : LipschitzWith 1 τ)
    (hm : MapsTo τ J J) (hl : α < 1) :
    let Q := ↥(cylinder x R 1)
    ∃ g : E → ↥(holderGraph (Prod.fst : Q × Q → Q) Prod.snd
      (fun q ↦ dist q.1 q.2 ^ (α : ℝ))),
      ContDiffAt ℝ ∞ g 0 ∧ ∀ᶠ a in 𝓝 0, ∀ p : Q,
        (g a).val.1 p = H (shift χ a p.val.space,τ p.val.time) :=
  exists_smooth_background x R ho hw hχ
    (hH.mono (fun _ hp ↦ ⟨hp.1,hp.2.1,hp.2.2.trans_lt hS⟩)) hτ hm hl.le

end Compact

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {S ε : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

example (L : E ≃L[ℝ] V) (e : Chart n X) (x : E)
    (hx : MapsTo L (Metric.closedBall x (R : ℝ)) e.val.target)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) {g : ℝ → ↥(closedForms n X)}
    (hg : SmoothMetricFamily g S) (hS : 1 < S) (l : M →L[ℝ] ℝ) (hl : α ≤ 1) :
    let P := ↥(cylinder x R 1)
    ∃ A : E → ↥(holderGraph (Prod.fst : P × P → P) Prod.snd
      (fun q ↦ dist q.1 q.2 ^ (α : ℝ))),
      ContDiffAt ℝ ∞ A 0 ∧ ∀ᶠ a in 𝓝 0, ∀ p : P,
        (A a).val.1 p = l (metricMatrix (g p.val.time) e (L (shift χ a p.val.space))) :=
  exists_moved_metric_in_coordinates L e x hx hχ hg hS l hl

example (L : E ≃L[ℝ] V) (e : Chart n X) (x : E)
    (hx : MapsTo L (Metric.closedBall x (R : ℝ)) e.val.target)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) {H : X × ℝ → ℝ}
    (hH : SmoothScalarFamily (n := n) H S) (h0 : ∀ y, H (y,0) = 0)
    (hS : 1 < S) (hε : 0 ≤ ε) (hl : α ≤ 1) :
    let P := ↥(cylinder x R 1)
    ∃ F : E → ↥(holderGraph (Prod.fst : P × P → P) Prod.snd
      (fun q ↦ dist q.1 q.2 ^ (α : ℝ))),
      ContDiffAt ℝ ∞ F 0 ∧ ∀ᶠ a in 𝓝 0, ∀ p : P,
        let y := e.val.symm (L (shift χ a p.val.space))
        (F a).val.1 p = rightTimeShift ε (fun t ↦ H (y,t)) p.val.time - H (y,p.val.time) :=
  exists_moved_delay_in_coordinates L e x hx hχ hH h0 hS hε hl


example (L : E ≃L[ℝ] V) (e : Chart n X) (x : E)
    (hx : MapsTo L (Metric.closedBall x (R : ℝ)) e.val.target)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) {g : ℝ → ↥(closedForms n X)}
    (hg : SmoothMetricFamily g S) (hS : 1 < S) (hl : α ≤ 1) :
    let P := ↥(cylinder x R 1)
    let G := holderGraph (Prod.fst : P × P → P) Prod.snd
      (fun q ↦ dist q.1 q.2 ^ (α : ℝ))
    let A := fun (a : E) (p : P) ↦ metricMatrix (g p.val.time) e (L (shift χ a p.val.space))
    ∀ i j : Fin n,
      (∃ u : E → ↥G, ContDiffAt ℝ ∞ u 0 ∧ ∀ᶠ a in 𝓝 0, ∀ p, (u a).val.1 p = (A a p i j).re) ∧
      (∃ v : E → ↥G, ContDiffAt ℝ ∞ v 0 ∧ ∀ᶠ a in 𝓝 0, ∀ p, (v a).val.1 p = (A a p i j).im) := by
  intro P G A i j
  let l : M →L[ℝ] ℂ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j).comp
    (ContinuousLinearMap.proj i)
  exact ⟨exists_moved_metric_in_coordinates L e x hx hχ hg hS (Complex.reCLM.comp l) hl,
    exists_moved_metric_in_coordinates L e x hx hχ hg hS (Complex.imCLM.comp l) hl⟩

end KAWA.MoveBackgroundClient

assert_no_sorry KAWA.LocalShift.exists_smooth_graph_of_compact
#print axioms KAWA.LocalShift.exists_smooth_graph_of_compact
assert_no_sorry KAWA.LocalShift.exists_smooth_background
#print axioms KAWA.LocalShift.exists_smooth_background
assert_no_sorry KAWA.LocalShift.exists_moved_metric_in_coordinates
#print axioms KAWA.LocalShift.exists_moved_metric_in_coordinates
assert_no_sorry KAWA.LocalShift.exists_moved_delay_in_coordinates
#print axioms KAWA.LocalShift.exists_moved_delay_in_coordinates
