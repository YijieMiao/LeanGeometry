module

public import OpenLowerFieldsComparison
import Mathlib.Util.AssertNoSorry

/-!
# Independent tests of lower fields, time translation and uniformity
-/

public section
namespace KAWA.OpenDomain.LowerFieldTests
open Matrix Complex Set KAWA.Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1300000

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => Matrix ι ι ℝ

section Fields

variable {L : EuclideanSpace ℝ ι ≃L[ℝ] (Fin n → ℂ)} {K : Set (Matrix ι ι ℝ)}
  {B : ℝ≥0} {S : Set (ParabolicPoint (EuclideanSpace ℝ ι))}
  {G : ℝ → EuclideanSpace ℝ ι → Matrix (Fin n) (Fin n) ℂ}

example : (EU ≃L[ℝ] V) → Set M → ℝ≥0 → Set (ParabolicPoint EU) → (ℝ → EU → Mat) → Prop :=
  LowerFields

example (hp : ∀ p ∈ S, (G p.time p.space).PosDef)
    (hg : ∀ p ∈ S, ‖G p.time p.space‖ ≤ B)
    (hd : ∀ p ∈ S, ‖(show SourceLinearMap EU Mat from fderiv ℝ (G p.time) p.space)‖ ≤ B)
    (hl : LipschitzOnWith B (fun p ↦ G p.time p.space) S)
    (hi : ∀ p ∈ S, ‖(G p.time p.space)⁻¹‖ ≤ B)
    (hli : LipschitzOnWith B (fun p ↦ (G p.time p.space)⁻¹) S)
    (hk : ∀ p ∈ S, complexHeatMatrix L (G p.time p.space) ∈ K)
    (ha : ∀ p ∈ S, ‖complexHeatMatrix L (G p.time p.space)‖ ≤ B)
    (hla : LipschitzOnWith B (fun p ↦ complexHeatMatrix L (G p.time p.space)) S) :
    LowerFields L K B S G := LowerFields.mk hp hg hd hl hi hli hk ha hla

example (h : LowerFields L K B S G) : ∀ p ∈ S, (G p.time p.space).PosDef := h.posDef
example (h : LowerFields L K B S G) : ∀ p ∈ S, ‖G p.time p.space‖ ≤ B := h.norm
example (h : LowerFields L K B S G) :
    ∀ p ∈ S, ‖(show SourceLinearMap EU Mat from fderiv ℝ (G p.time) p.space)‖ ≤ B := h.deriv
example (h : LowerFields L K B S G) :
    LipschitzOnWith B (fun p ↦ G p.time p.space) S := h.lip
example (h : LowerFields L K B S G) : ∀ p ∈ S, ‖(G p.time p.space)⁻¹‖ ≤ B := h.inv_norm
example (h : LowerFields L K B S G) :
    LipschitzOnWith B (fun p ↦ (G p.time p.space)⁻¹) S := h.inv_lip
example (h : LowerFields L K B S G) :
    ∀ p ∈ S, complexHeatMatrix L (G p.time p.space) ∈ K := h.principal_mem
example (h : LowerFields L K B S G) :
    ∀ p ∈ S, ‖complexHeatMatrix L (G p.time p.space)‖ ≤ B := h.principal_norm
example (h : LowerFields L K B S G) :
    LipschitzOnWith B (fun p ↦ complexHeatMatrix L (G p.time p.space)) S :=
  h.principal_lip

example (h : LowerFields L K B S G) (i j : ι) :
    LipschitzOnWith B (fun p ↦ complexHeatMatrix L (G p.time p.space) i j) S :=
  h.principal_entries i j

example {x : EU} {R T : ℝ≥0} (h : LowerFields L K B (cylinder x R T) G) :
    complexHeatMatrix L (G 0 x) ∈ K := h.principal_center

example {S' : Set (ParabolicPoint EU)} {B' : ℝ≥0}
    (h : LowerFields L K B S G) (hs : S' ⊆ S) (hb : B ≤ B') :
    LowerFields L K B' S' G := h.mono hs hb

example {o x : EU} {r ε s : ℝ} {τ : ℝ≥0∞} {R T : ℝ≥0}
    (h : LowerFields L K B (parabolicCylinder {t : ℝ | ε ≤ t ∧ ENNReal.ofReal t < τ}
      (Metric.closedBall o r)) G)
    (hx : Metric.closedBall x (R : ℝ) ⊆ Metric.closedBall o r)
    (hs : ε ≤ s) (ht : ENNReal.ofReal (s+T) < τ) :
    LowerFields L K B (cylinder x R T) (fun t y ↦ G (s+t) y) :=
  h.on_shifted_cylinder hx hs ht

end Fields

variable [DecidableEq ι] {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {b : ↥(closedForms n X)}

example (hb : IsKahler b)
    {U : Set X} (hu : IsOpen U) (e : Chart n X) (L : EU ≃L[ℝ] V) (o : EU)
    {r R : ℝ} (hr : r < R) (hs : MapsTo L (Metric.closedBall o R) e.val.target)
    (hin : ∀ z ∈ Metric.closedBall o R, e.val.symm (L z) ∈ U) {N : ℝ} (hN : 0 < N) :
    ∃ K : Set M, IsCompact K ∧ (∀ A ∈ K, A.PosDef) ∧
    ∃ D : ℝ → ℝ≥0, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ D₀ : ℝ≥0,
    ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ (x : EU) (ρ T : ℝ≥0) (s : ℝ),
        Metric.closedBall x (ρ : ℝ) ⊆ Metric.closedBall o r →
        0 ≤ s → ENNReal.ofReal (s+T) < τ →
        let G := fun t y ↦ metricMatrix (w (s+t)) e (L y)
        LowerFields L K D₀ (cylinder x ρ T) G ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ s → LowerFields L K (D ε) (cylinder x ρ T) G :=
  lower_fields_of_comparison hb hu e L o hr hs hin hN

/-- Use a common delayed bound for actual freezing points and entries,
with no finite upper limit on the translated clocks. -/
example (hb : IsKahler b)
    {U : Set X} (hu : IsOpen U) (e : Chart n X) (L : EU ≃L[ℝ] V) (o : EU)
    {r R : ℝ} (hr : r < R) (hs : MapsTo L (Metric.closedBall o R) e.val.target)
    (hin : ∀ z ∈ Metric.closedBall o R, e.val.symm (L z) ∈ U)
    {N ε : ℝ} (hN : 0 < N) (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ (∀ A ∈ K, A.PosDef) ∧
    ∃ C : ℝ≥0, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ →
    ∀ w : ℝ → ↥(closedForms n X), IsKahlerRicciFlowOn w₀ w ⊤ →
      (∀ t : ℝ, 0 ≤ t → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ (x : EU) (ρ T : ℝ≥0) (s : ℝ),
        Metric.closedBall x (ρ : ℝ) ⊆ Metric.closedBall o r → ε ≤ s →
        let G := fun t y ↦ metricMatrix (w (s+t)) e (L y)
        let A := fun t y ↦ complexHeatMatrix L (G t y)
        A 0 x ∈ K ∧ (∀ p ∈ cylinder x ρ T, (A p.time p.space).PosDef) ∧
        ∀ i j, LipschitzOnWith C (fun p ↦ A p.time p.space i j) (cylinder x ρ T) := by
  obtain ⟨K,hK,hpos,D,hD⟩ := lower_fields_of_comparison hb hu e L o hr hs hin hN
  refine ⟨K,hK,hpos,D ε,?_⟩
  intro w₀ hw₀ w hw hc x ρ T s hx hεs
  obtain ⟨_,h⟩ := hD w₀ hw₀
  have h' := (h ⊤ w hw (fun t ht _ ↦ hc t ht) x ρ T s hx
    (hε.le.trans hεs) ENNReal.ofReal_lt_top).2 ε hε hεs
  exact ⟨h'.principal_center,fun p hp ↦ hpos _ (h'.principal_mem p hp),h'.principal_entries⟩

end KAWA.OpenDomain.LowerFieldTests

assert_no_sorry KAWA.OpenDomain.LowerFields
#print axioms KAWA.OpenDomain.LowerFields
assert_no_sorry KAWA.OpenDomain.LowerFields.mk
#print axioms KAWA.OpenDomain.LowerFields.mk
assert_no_sorry KAWA.OpenDomain.LowerFields.posDef
#print axioms KAWA.OpenDomain.LowerFields.posDef
assert_no_sorry KAWA.OpenDomain.LowerFields.norm
#print axioms KAWA.OpenDomain.LowerFields.norm
assert_no_sorry KAWA.OpenDomain.LowerFields.deriv
#print axioms KAWA.OpenDomain.LowerFields.deriv
assert_no_sorry KAWA.OpenDomain.LowerFields.lip
#print axioms KAWA.OpenDomain.LowerFields.lip
assert_no_sorry KAWA.OpenDomain.LowerFields.inv_norm
#print axioms KAWA.OpenDomain.LowerFields.inv_norm
assert_no_sorry KAWA.OpenDomain.LowerFields.inv_lip
#print axioms KAWA.OpenDomain.LowerFields.inv_lip
assert_no_sorry KAWA.OpenDomain.LowerFields.principal_mem
#print axioms KAWA.OpenDomain.LowerFields.principal_mem
assert_no_sorry KAWA.OpenDomain.LowerFields.principal_norm
#print axioms KAWA.OpenDomain.LowerFields.principal_norm
assert_no_sorry KAWA.OpenDomain.LowerFields.principal_lip
#print axioms KAWA.OpenDomain.LowerFields.principal_lip
assert_no_sorry KAWA.OpenDomain.LowerFields.principal_entries
#print axioms KAWA.OpenDomain.LowerFields.principal_entries
assert_no_sorry KAWA.OpenDomain.LowerFields.principal_center
#print axioms KAWA.OpenDomain.LowerFields.principal_center
assert_no_sorry KAWA.OpenDomain.LowerFields.mono
#print axioms KAWA.OpenDomain.LowerFields.mono
assert_no_sorry KAWA.OpenDomain.LowerFields.on_shifted_cylinder
#print axioms KAWA.OpenDomain.LowerFields.on_shifted_cylinder
assert_no_sorry KAWA.OpenDomain.lower_fields_of_comparison
#print axioms KAWA.OpenDomain.lower_fields_of_comparison
