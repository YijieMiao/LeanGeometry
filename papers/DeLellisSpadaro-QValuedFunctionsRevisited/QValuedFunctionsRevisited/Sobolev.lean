module

public import QValuedFunctionsRevisited.Matching
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Intrinsic Sobolev maps with unordered values

De Lellis–Spadaro, Definitions 0.5–0.6, on an open Euclidean set. Functions
are represented on the ambient space and all integral and almost-everywhere
conditions are restricted to the domain. The membership predicate uses
measurability up to a null set. A least bound represents each intrinsic
partial derivative. Energy is expressed as a relation so its uniqueness
and its existence can be addressed separately.
-/

public section
noncomputable section
namespace BoundaryMinimizers
open MeasureTheory Set Filter
open scoped ENNReal ContDiff

abbrev Source (m : ℕ) := EuclideanSpace ℝ (Fin m)

variable {m Q : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Distributional partial derivative on Ω, tested against C∞ functions supported in Ω. -/
@[expose] def IsWeakPartial (Ω : Set (Source m)) (f g : Source m → ℝ) (j : Fin m) : Prop :=
  ∀ φ : Source m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x in Ω, g x * φ x) = -(∫ x in Ω, f x * fderiv ℝ φ x (EuclideanSpace.single j 1))

/-- Simultaneous Lᵖ bounds on scalar distance probes, with the exceptional set allowed
to depend on the test tuple T. -/
@[expose] def IsSobolevBound (Ω : Set (Source m)) (p : ℝ≥0∞) (u : Source m → Sym E Q)
    (b : Fin m → Source m → ℝ) : Prop :=
  (∀ j, MemLp (b j) p (volume.restrict Ω) ∧ 0 ≤ᵐ[volume.restrict Ω] b j) ∧
  ∀ T : Sym E Q,
    MemLp (fun x => matchingDist (u x) T) p (volume.restrict Ω) ∧
    ∀ j, ∃ g : Source m → ℝ, MemLp g p (volume.restrict Ω) ∧
      IsWeakPartial Ω (fun x => matchingDist (u x) T) g j ∧
      ∀ᵐ x ∂volume.restrict Ω, |g x| ≤ b j x

/-- Definition 0.5, using the Borel structure of Almgren's metric. -/
@[expose] def MemMetricSobolev (Ω : Set (Source m)) (p : ℝ≥0∞) (u : Source m → Sym E Q) : Prop :=
  letI := matchingMetric Q E
  letI : MeasurableSpace (Sym E Q) := borel (Sym E Q)
  1 ≤ p ∧ AEMeasurable u (volume.restrict Ω) ∧ ∃ b, IsSobolevBound Ω p u b

/-- The least derivative bounds in Definition 0.5, taken coordinate by coordinate a.e. -/
@[expose] def IsLeastSobolevBound (Ω : Set (Source m)) (p : ℝ≥0∞) (u : Source m → Sym E Q)
    (b : Fin m → Source m → ℝ) : Prop :=
  IsSobolevBound Ω p u b ∧ ∀ c, IsSobolevBound Ω p u c →
    ∀ j, b j ≤ᵐ[volume.restrict Ω] c j

theorem IsLeastSobolevBound.ae_eq {Ω : Set (Source m)} {p : ℝ≥0∞} {u : Source m → Sym E Q}
    {b c : Fin m → Source m → ℝ} (hb : IsLeastSobolevBound Ω p u b)
    (hc : IsLeastSobolevBound Ω p u c) (j : Fin m) :
    b j =ᵐ[volume.restrict Ω] c j := by
  filter_upwards [hb.2 c hc.1 j, hc.2 b hb.1 j] with x h₁ h₂ using le_antisymm h₁ h₂

/-- Definition 0.6 for a Euclidean domain, with the energy convention ∫ ∑ⱼ |∂ⱼu|². -/
@[expose] def HasDirichletEnergy (Ω : Set (Source m)) (u : Source m → Sym E Q) (D : ℝ) : Prop :=
  MemMetricSobolev Ω 2 u ∧ ∃ b, IsLeastSobolevBound Ω 2 u b ∧
    D = ∫ x in Ω, ∑ j, (b j x) ^ 2

theorem HasDirichletEnergy.unique {Ω : Set (Source m)} {u : Source m → Sym E Q} {D D' : ℝ}
    (h : HasDirichletEnergy Ω u D) (h' : HasDirichletEnergy Ω u D') : D = D' := by
  obtain ⟨_, b, hb, rfl⟩ := h
  obtain ⟨_, c, hc, rfl⟩ := h'
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (hb.ae_eq hc)] with x hx
  exact Finset.sum_congr rfl (fun i _ => congrArg (· ^ 2) (hx i))

theorem HasDirichletEnergy.nonneg {Ω : Set (Source m)} {u : Source m → Sym E Q} {D : ℝ}
    (h : HasDirichletEnergy Ω u D) : 0 ≤ D := by
  obtain ⟨_, b, _, rfl⟩ := h
  exact integral_nonneg (fun x => Finset.sum_nonneg fun j _ => sq_nonneg (b j x))

end BoundaryMinimizers
