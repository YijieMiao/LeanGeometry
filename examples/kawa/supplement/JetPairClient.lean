module

import JetPair
import Mathlib.Util.AssertNoSorry

/-! # Reindex a local vector system with unchanged principal symbol -/

noncomputable section
namespace KAWA.OpenDomain.JetPairTests

open Set KAWA.Cutoff
open scoped Matrix.Norms.Elementwise NNReal
open DifferentialGeometry.Analysis.Schauder

assert_no_sorry SymbolBounds.suffix_half
#print axioms SymbolBounds.suffix_half
assert_no_sorry JetBounds.suffix_pair
#print axioms JetBounds.suffix_pair

variable {κ : Type*} [Fintype κ]
local notation "V" => EuclideanSpace ℝ κ
variable {p₀ : EuclideanSpace ℝ κ} {r s τ M N A : ℝ≥0}
    {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y]

example {a : ℝ → V → Matrix κ κ ℝ} {K : Set (Matrix κ κ ℝ)}
    (h : SymbolBounds K A (cylinder p₀ r τ) a) (hs : s < τ) (hr : 0 < r) :
    SymbolBounds K A (cylinder p₀ (r / 2) (τ - s)) (fun u z ↦ a ((s : ℝ) + u) z) :=
  h.suffix_half hs hr

example {u : ℝ → V → W} {w : ℝ → V → Y}
    (h : JetBounds M (cylinder p₀ r τ) u w) (hs : s < τ) (hr : 0 < r)
    (h₁ : LipschitzOnWith N (fun p : ParabolicPoint V ↦ fderiv ℝ (u p.time) p.space)
      {p ∈ cylinder p₀ (r / 2) τ | (s : ℝ) ≤ p.time})
    (h₂ : ∀ p ∈ {p ∈ cylinder p₀ (r / 2) τ | (s : ℝ) ≤ p.time},
      ‖fderiv ℝ (fderiv ℝ (u p.time)) p.space‖ ≤ N) :
    JetBounds (max M N) (cylinder p₀ (r / 2) (τ - s))
      (fun t z ↦ (u ((s : ℝ) + t) z, fderiv ℝ (u ((s : ℝ) + t)) z))
      (fun t z ↦ w ((s : ℝ) + t) z) :=
  h.suffix_pair hs hr h₁ h₂

end KAWA.OpenDomain.JetPairTests
