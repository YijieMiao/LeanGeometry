module

import WeightedSource
import Mathlib.Util.AssertNoSorry

namespace KAWA.Cutoff
open Set
open scoped NNReal Matrix.Norms.Elementwise
open DifferentialGeometry.Analysis.Schauder

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

assert_no_sorry SourceLinearMap
assert_no_sorry half_weight_control
assert_no_sorry weighted_metric_source
#print axioms SourceLinearMap
#print axioms half_weight_control
#print axioms weighted_metric_source

variable {n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Der" => SourceLinearMap V Mat

example {S : Set (ParabolicPoint E)}
    {f : ParabolicPoint E → F} {χ : ParabolicPoint E → ℝ} {M B L : ℝ≥0}
    (hχ : ∀ p ∈ S, χ p ∈ Icc (0 : ℝ) 1)
    (hf : ∀ p ∈ S, ‖f p‖ ≤ M) (hc : LipschitzOnWith B χ S)
    (hw : LipschitzOnWith L (fun p ↦ χ p ^ 2 • f p) S) :
    Controlled (1/2) (M + NNReal.sqrt (2*M*(L+B*M))) S (fun p ↦ χ p • f p) :=
  half_weight_control hχ hf hc hw

example (M : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ {S : Set (ParabolicPoint E)} {G : ParabolicPoint E → Mat}
      {D : ParabolicPoint E → Der} {χ : ParabolicPoint E → ℝ} {B L : ℝ≥0},
      (∀ p ∈ S, χ p ∈ Icc (0 : ℝ) 1) →
      (∀ p ∈ S, ‖D p‖ ≤ M) →
      Controlled (1/2) M S (fun p ↦ (G p)⁻¹) →
      LipschitzOnWith B χ S →
      LipschitzOnWith L (fun p ↦ χ p ^ 2 • D p) S →
      Controlled (1/2) (K*(M + NNReal.sqrt (2*M*(L+B*M)))) S
        (fun p ↦ χ p^2 • metricHeatSource (G p) (D p)) :=
  weighted_metric_source M

end KAWA.Cutoff
