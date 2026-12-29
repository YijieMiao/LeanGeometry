module

import JetInduction
import Mathlib.Util.AssertNoSorry

/-! Independent checks with the uniform constants before the solution. -/


noncomputable section
namespace KAWA.OpenDomain
open Matrix Set Filter KAWA.Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2100000

variable {ι : Type} [Fintype ι]
  {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
local notation "EU" => EuclideanSpace ℝ ι
local notation "M" => Matrix ι ι ℝ
local notation "D" => EU →L[ℝ] F
local notation "H(" g "," z ")" => fderiv ℝ (fderiv ℝ g) z
local notation "J(" t ")" => Icc (0 : ℝ) (t : ℝ)
local notation "PP" => ParabolicPoint EU
local notation "B(" x "," R ")" => Metric.closedBall x (R : ℝ)

variable [DecidableEq ι] [Nonempty ι]
local notation "Src" => Z × F × D
local notation "Wt" => (Z × F × ℝ) × D

assert_no_sorry SymbolBounds
#print axioms SymbolBounds
assert_no_sorry SymbolBounds.entries
#print axioms SymbolBounds.entries
assert_no_sorry JetBounds
#print axioms JetBounds
assert_no_sorry squared_profile
#print axioms squared_profile
assert_no_sorry cylinder_gain
#print axioms cylinder_gain
assert_no_sorry spatial_jet_bounds
#print axioms spatial_jet_bounds

example (K : Set M) (hk : IsCompact K) (hK : ∀ A ∈ K, A.PosDef)
    (P : Src → F) (Q : Wt → F) (hq : ContDiff ℝ 1 Q)
    (hew : ∀ z v c w, c^2 • P (z,v,w) = Q ((z,v,c),c • w))
    (o : EU) (r : ℝ) (L : ℝ≥0) :
    ∀ᶠ R : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), ∀ d : ℝ≥0, ∀ b : EU → F,
      (∀ z ∈ B(o,r), ContDiffAt ℝ 3 b z) →
      ∀ B : ℝ≥0, ∃ C : ℝ≥0, ∀ x : EU, B(x,R) ⊆ B(o,r) →
      ∀ T : ℝ≥0, 0 < T → T ≤ R^2 → ∀ U : Set EU, IsOpen U → B(x,R) ⊆ U →
      ∀ (G : ℝ → EU → F) (y : ℝ → EU → Z) (a : ℝ → EU → M),
      LocallySmoothOnProduct J(T) U G →
      (∀ t ∈ J(T), ∀ z ∈ U, HasDerivWithinAt (fun s ↦ G s z)
        (matrixLap (a t z) H(G t,z) + P (y t z,G t z,fderiv ℝ (G t) z)) J(T) t) →
      SymbolBounds K L (cylinder x R T) a →
      JetBounds B (cylinder x R T) G y →
      (d = 0 → ∀ z ∈ B(x,R), G 0 z = b z) →
      let S := {p ∈ cylinder x (R/2) T | (d:ℝ) ≤ p.time}
      LipschitzOnWith C (fun p ↦ fderiv ℝ (G p.time) p.space) S ∧
      ∀ p ∈ S, ‖H(G p.time,p.space)‖ ≤ C :=
  cylinder_gain K hk hK P Q hq hew o r L

example (k : ℕ) (K : Set M) (hk : IsCompact K)
    (hK : ∀ A ∈ K, A.PosDef) (a : Z → M) (P : Src → F) (Y : Src → (EU →L[ℝ] Z))
    (ha : ContDiff ℝ ∞ a) (hP : ContDiff ℝ ∞ P) (hY : ContDiff ℝ ∞ Y)
    (Q : Wt → F) (hq : ContDiff ℝ 1 Q)
    (hew : ∀ z v c w, c^2 • P (z,v,w) = Q ((z,v,c),c • w))
    (o : EU) (r : ℝ) (L : ℝ≥0) :
    ∀ᶠ R : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), ∃ W : ℝ≥0, 0 < W ∧
      ∀ d : ℝ≥0, ∀ b : EU → F, (∀ z ∈ B(o,r), ContDiffAt ℝ ∞ b z) →
      ∀ B : ℝ≥0, ∃ C : ℝ≥0, ∀ x : EU, B(x,R) ⊆ B(o,r) →
      ∀ T : ℝ≥0, 0 < T → T ≤ W → ∀ U : Set EU, IsOpen U → B(x,R) ⊆ U →
      ∀ (G : ℝ → EU → F) (y : ℝ → EU → Z),
      LocallySmoothOnProduct J(T) U G → LocallySmoothOnProduct J(T) U y →
      (∀ t ∈ J(T), ∀ z ∈ U, HasDerivWithinAt (fun s ↦ G s z)
        (matrixLap (a (y t z)) H(G t,z) + P (y t z,G t z,fderiv ℝ (G t) z)) J(T) t) →
      (∀ t ∈ J(T), ∀ z ∈ U, fderiv ℝ (y t) z = Y (y t z,G t z,fderiv ℝ (G t) z)) →
      SymbolBounds K L (cylinder x R T) (fun t z ↦ a (y t z)) →
      JetBounds B (cylinder x R T) G y →
      (d = 0 → ∀ z ∈ B(x,R), G 0 z = b z) →
      ∀ t : ℝ, d ≤ t → t ≤ T → ∀ j ≤ k, ‖iteratedFDeriv ℝ j (G t) x‖ ≤ C :=
  spatial_jet_bounds k K hk hK a P Y ha hP hY Q hq hew o r L

end KAWA.OpenDomain
