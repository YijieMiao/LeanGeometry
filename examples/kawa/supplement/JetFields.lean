module

public import ProfileBounds
public import OpenFields
public import FreezeInteriorRadius
import all OpenInitial
import all OpenFields

/-!
# Lower bounds needed to iterate the local estimate

The symbol and its parabolic Lipschitz bound are kept fixed when passing
from a field to its spatial derivatives. Only bounds on the fields grow.
-/

public section
noncomputable section
namespace KAWA.OpenDomain
open Matrix Set Filter KAWA.Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2100000

variable {ι : Type*} [Fintype ι]
  {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
local notation "EU" => EuclideanSpace ℝ ι
local notation "M" => Matrix ι ι ℝ
local notation "D" => EU →L[ℝ] F
local notation "H(" g "," z ")" => fderiv ℝ (fderiv ℝ g) z
local notation "J(" t ")" => Icc (0 : ℝ) (t : ℝ)
local notation "PP" => ParabolicPoint EU
local notation "B(" x "," R ")" => Metric.closedBall x (R : ℝ)

omit [FiniteDimensional ℝ F] in
theorem squared_profile {U : Set EU} (hu : IsOpen U) {T R : ℝ≥0}
    (hT : 0 < T) {G : ℝ → EU → F} (hg : LocallySmoothOnProduct J(T) U G)
    (x : EU) (hx : B(x,R) ⊆ U)
    (χ : ℝ → EU → ℝ) (hχ : ContDiff ℝ 2 (fun p : ℝ × EU ↦ χ p.1 p.2))
    (b : EU → F)
    (hb : ∀ y ∈ Metric.closedBall x (R : ℝ), ContDiffAt ℝ 2 b y) :
    let u := fun t y ↦ G t y - b y
    let v := fun t y ↦ χ t y ^ 2 • u t y
    let S := J(T) ×ˢ Metric.closedBall x (R : ℝ)
    ContinuousOn (fun p : ParabolicPoint EU ↦ v p.time p.space) (cylinder x R T) ∧
    ContinuousOn (fun p : ℝ × EU ↦ (fderiv ℝ (fderiv ℝ (v p.1)) p.2,
      derivWithin (fun t ↦ v t p.2) J(T) p.1)) S ∧
    ContinuousOn (fun p : ℝ × EU ↦ fderiv ℝ (v p.1) p.2) S ∧
    (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (u p.time) p.space) ∧
    (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (χ p.time) p.space ∧
      HasDerivWithinAt (fun t ↦ χ t p.space)
        (derivWithin (fun t ↦ χ t p.space) J(T) p.time) J(T) p.time) := by
  intro u v S
  have hsub : S ⊆ J(T) ×ˢ U := fun _ hp ↦ ⟨hp.1,hx hp.2⟩

  have hj (p : ℝ × EU) (hp : p ∈ S) :
      ContinuousWithinAt (fun q : ℝ × EU ↦ v q.1 q.2) S p ∧
      ContinuousWithinAt (fun q : ℝ × EU ↦ (fderiv ℝ (fderiv ℝ (v q.1)) q.2,
        derivWithin (fun t ↦ v t q.2) J(T) q.1)) S p ∧
      ContinuousWithinAt (fun q : ℝ × EU ↦ fderiv ℝ (v q.1) q.2) S p := by
    obtain ⟨G₁,hG,he⟩ := hg p.1 p.2 hp.1 (hx hp.2)
    let H := fun q : ℝ × EU ↦ χ q.1 q.2 ^ 2 • (G₁ q - b q.2)
    have hH : ContDiffAt ℝ 2 H p := (hχ.contDiffAt.pow 2).smul
      ((hG.of_le (by simp)).sub ((hb p.2 hp.2).comp p contDiffAt_snd))
    have he' : (fun q : ℝ × EU ↦ v q.1 q.2) =ᶠ[𝓝[J(T) ×ˢ U] p] H := by
      filter_upwards [he] with q hq using congrArg (fun m ↦ χ q.1 q.2 ^ 2 • (m - b q.2)) hq
    have h := closed_jets_at (g := v) hu hT (hsub hp) hH he'
    exact ⟨h.1.mono hsub,h.2.1.mono hsub,h.2.2.mono hsub⟩
  have hc : ContinuousOn (fun q : ℝ × EU ↦ v q.1 q.2) S := fun p hp ↦ (hj p hp).1
  refine ⟨hc.comp (continuous_parabolicPoint_time.prodMk continuous_snd).continuousOn
    (fun _ hp ↦ hp),fun p hp ↦ (hj p hp).2.1,fun p hp ↦ (hj p hp).2.2,?_,?_⟩
  · intro p hp
    exact ((hg.closed_fields hu hT x hx).2.2.2.2.1 p hp).sub (hb p.space hp.2)
  intro p _
  have h₁ : ContDiff ℝ 2 (χ p.time) := hχ.comp (contDiff_const.prodMk contDiff_id)
  have h₂ : ContDiff ℝ 2 (fun t ↦ χ t p.space) := hχ.comp (contDiff_id.prodMk contDiff_const)
  exact ⟨h₁.contDiffAt,
    ((h₂.differentiable (by norm_num) p.time).differentiableWithinAt).hasDerivWithinAt⟩


structure SymbolBounds (K : Set M) (A : ℝ≥0) (S : Set PP) (a : ℝ → EU → M) : Prop where
  mem : ∀ p ∈ S, a p.time p.space ∈ K
  norm : ∀ p ∈ S, ‖a p.time p.space‖ ≤ A
  lip : LipschitzOnWith A (fun p ↦ a p.time p.space) S

structure JetBounds (B : ℝ≥0) (S : Set PP) (G : ℝ → EU → F) (y : ℝ → EU → Z) : Prop where
  norm : ∀ p ∈ S, ‖G p.time p.space‖ ≤ B
  deriv : ∀ p ∈ S, ‖fderiv ℝ (G p.time) p.space‖ ≤ B
  lip : LipschitzOnWith B (fun p ↦ G p.time p.space) S
  aux : ∀ p ∈ S, ‖y p.time p.space‖ ≤ B
  auxLip : LipschitzOnWith B (fun p ↦ y p.time p.space) S

theorem SymbolBounds.entries {K : Set M} {A : ℝ≥0} {S : Set PP} {a : ℝ → EU → M}
    (ha : SymbolBounds K A S a) (i j : ι) :
    LipschitzOnWith A (fun p ↦ a p.time p.space i j) S := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
  have hd := ha.lip.dist_le_mul p hp q hq
  rw [dist_eq_norm] at hd ⊢
  exact (Matrix.norm_apply_le_norm
    (a p.time p.space - a q.time q.space)).trans hd

end KAWA.OpenDomain
