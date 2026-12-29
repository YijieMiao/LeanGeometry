module

public import LeanGeometry.Geometry.Complex.AnalyticOperations
public import LeanGeometry.Geometry.Kahler.MetricDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.FinCases

/-!
# Top-power mass on the regular part of a complex surface subvariety

Tosatti §2.4, pp. 8–9, (2.4). We use a fixed smooth semipositive
representative. Integrate the nonnegative density by taking the supremum
over finite disjoint measurable coordinate pieces of the regular part.
At a surface point the density is 2! times the volume density, in the ambient
coordinates. At a curve point the adapted chart parametrizes the curve by
ζ ↦ (ζ,0). The integral then uses the value on the two real coordinate
vectors v and iv. Points of dimension zero make no contribution.
-/

public section
noncomputable section
namespace KAWA
open Set Filter MeasureTheory IsManifold
open scoped ContDiff Manifold Topology ENNReal ComplexOrder
local notation "V" => (Fin 2 → ℂ)
local notation "J" => 𝓘(ℂ,V)
set_option maxHeartbeats 1400000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold J ω X]
    [T2Space X] [CompactSpace X]

@[expose] def curveAxis (ζ : ℂ) : V := ![ζ,0]

@[expose] def curveVector (e : OpenPartialHomeomorph X V) (f : Chart 2 X) (ζ : ℂ) : V :=
  fderiv ℂ (f.val ∘ e.symm) (curveAxis ζ) ![1,0]

@[expose] def curveDensity (q : ↥(closedForms 2 X)) (e : OpenPartialHomeomorph X V)
    (f : Chart 2 X) (ζ : ℂ) : ℝ :=
  let v := curveVector e f ζ
  q.val f (f.val (e.symm (curveAxis ζ))) ![v,Complex.I • v]

@[expose] def surfaceDensity (q : ↥(closedForms 2 X)) (f : Chart 2 X) (z : V) : ℝ :=
  8 * (metricMatrix q f z).det.re

/-- An ordinary chart in the interior, or an adapted chart at a smooth
curve point. The ambient chart f is used only to evaluate the form. -/
inductive RegularPiece (A : Set X) where
  | surface (f : Chart 2 X) (D : Set V) (hD : MeasurableSet D)
      (h : ∀ z ∈ D, z ∈ f.val.target ∧ f.val.symm z ∈ interior A)
  | curve (e : OpenPartialHomeomorph X V) (he : e ∈ maximalAtlas J ω X)
      (hA : ∀ y ∈ e.source, y ∈ A ↔ e y 1 = 0)
      (f : Chart 2 X) (D : Set ℂ) (hD : MeasurableSet D)
      (h : ∀ z ∈ D, curveAxis z ∈ e.target ∧ e.symm (curveAxis z) ∈ f.val.source)

variable {A : Set X}

@[expose] def RegularPiece.carrier : RegularPiece A → Set X
  | .surface f D _ _ => f.val.symm '' D
  | .curve e _ _ _ D _ _ => (e.symm ∘ curveAxis) '' D

@[expose] def RegularPiece.mass (q : ↥(closedForms 2 X)) : RegularPiece A → ℝ≥0∞
  | .surface f D _ _ => ∫⁻ z in D, ENNReal.ofReal (surfaceDensity q f z)
  | .curve e _ _ f D _ _ => ∫⁻ z in D, ENNReal.ofReal (curveDensity q e f z)

@[expose] def regularMass (q : ↥(closedForms 2 X)) (A : Set X) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (p : Fin k → RegularPiece A)
    (_ : Pairwise (fun i j ↦ Disjoint (p i).carrier (p j).carrier)), ∑ i, (p i).mass q

omit [IsManifold J ω X] [T2Space X] [CompactSpace X] in
theorem regularMass_zero_iff (q : ↥(closedForms 2 X)) :
    regularMass q A = 0 ↔ ∀ p : RegularPiece A, p.mass q = 0 := by
  constructor
  · intro he p
    have h : Pairwise (fun i j : Fin 1 ↦ Disjoint ((fun _ ↦ p) i).carrier ((fun _ ↦ p) j).carrier) :=
      fun _ _ hne ↦ (hne (Subsingleton.elim _ _)).elim
    have hl : (∑ _ : Fin 1, p.mass q) ≤ regularMass q A :=
      le_iSup_of_le 1 (le_iSup_of_le (fun _ ↦ p) (le_iSup_of_le h le_rfl))
    simpa [he] using hl
  · intro h
    simp [regularMass,h]

/-- Equation (2.4) on surfaces for a smooth semipositive representative. -/
@[expose] def surfaceNullLocus (q : ↥(closedForms 2 X)) : Set X :=
  {x | ∃ A : Set X, IsIrreducibleAnalyticSubvariety V A ∧ A.Nontrivial ∧
    regularMass q A = 0 ∧ x ∈ A}

end KAWA
