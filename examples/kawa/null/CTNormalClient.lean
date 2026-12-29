module

import CTNormalUpper
import CTNormalFinite
import Mathlib.Util.AssertNoSorry

/-! # Typed clients of the normal extension in actual Kähler charts -/

noncomputable section
namespace KAWA.CT
open Matrix Set Filter
open scoped Matrix.Norms.Elementwise Manifold ContDiff Topology MatrixOrder ComplexOrder

variable {p k : ℕ} {ρ : Type*} [Finite ρ]
local notation "V" => (Fin (p + k) → ℂ)
local notation "W" => (Fin k → ℂ)
local notation "J" => tangentIncl p k
local notation "P" => tangentCoords p k
local notation "N" => normalCoords p k
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (p + k) → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin (p + k) → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b a : ↥(closedForms (p + k) X)} {ε : ℝ}

example (x : V) (v : V) (A : ℝ) :
    (star v ⬝ᵥ leviMatrix (fderiv ℝ (fderiv ℝ
      (fun y : V ↦ A * ∑ i : Fin p, ‖y (Fin.castAdd k i)‖ ^ 2)) x) *ᵥ v).re =
      A * ∑ i : Fin p, ‖v (Fin.castAdd k i)‖ ^ 2 := by
  simp_rw [← normalCoords_sq]
  exact lineValue_levi_normal N A x v

example (hb : IsKahler b) (e : ρ → Chart (p + k) X)
    {K : ρ → Set V} {S : ρ → Set W}
    (hK : ∀ j, IsCompact (K j)) (hKD : ∀ j, K j ⊆ (e j).val.target)
    (hKN : ∀ j, ∀ x ∈ K j, ∀ i : Fin p, x (Fin.castAdd k i) = 0)
    (hε : 0 < ε) {g : ρ → V → ℝ}
    (hg : ∀ j, ∀ x ∈ (e j).val.target, ContDiffAt ℝ ∞ (g j) x)
    {f : ρ → W → ℝ} (hf : ∀ j, ∀ y ∈ S j, J y ∈ (e j).val.target → ContDiffAt ℝ ∞ (f j) y)
    (ht : ∀ j, ∀ y ∈ S j, J y ∈ (e j).val.target →
      (3 * ε) • (metricMatrix b (e j) (J y)).submatrix (Fin.natAdd p) (Fin.natAdd p) ≤
        (metricMatrix a (e j) (J y)).submatrix (Fin.natAdd p) (Fin.natAdd p) +
        leviMatrix (fderiv ℝ (fderiv ℝ (fun t ↦ f j t + g j (J t))) y)) :
    ∃ B : ρ → Set V, (∀ j, IsOpen (B j) ∧ K j ⊆ B j ∧ B j ⊆ (e j).val.target) ∧
      ∃ A : ℝ, 0 < A ∧ ∀ j, ∀ x ∈ B j, P x ∈ S j →
        (2 * ε) • metricMatrix b (e j) x ≤ metricMatrix a (e j) x +
          leviMatrix (fderiv ℝ (fderiv ℝ (fun y : V ↦ f j (fun i ↦ y (Fin.natAdd p i)) +
            A * (∑ i : Fin p, ‖y (Fin.castAdd k i)‖ ^ 2) + g j y)) x) := by
  obtain ⟨R, U, B, h, ha⟩ := exists_finite_normal_extension (D := fun j ↦ (e j).val.target)
    (α := fun j ↦ metricMatrix a (e j)) (Ω := fun j ↦ metricMatrix b (e j))
    hK (fun j ↦ (e j).val.open_target) hKD hKN hε
    (fun j _ hx ↦ ⟨(metricMatrix_smooth a (e j) hx).continuousAt, metricMatrix_isHermitian _ _ hx⟩)
    (fun j _ hx ↦ ⟨(metricMatrix_smooth b (e j) hx).continuousAt, metricMatrix_posDef hb _ hx⟩)
    hg hf ht
  obtain ⟨A, hA, hL⟩ := ha.exists
  refine ⟨B, ?_, A, hA, ?_⟩
  · intro j
    obtain ⟨_, _, ho, hkr, _, hru, _, hub, hbd, _⟩ := h j
    exact ⟨ho, hkr.trans (subset_closure.trans (hru.trans (subset_closure.trans hub))), hbd⟩
  · intro j x hx hs
    rw [← normalExtension_coords]
    exact (hL j x hx hs).2

example {x : X} {u : X → WithBot ℝ} (e : Chart (p + k) X) (hx : x ∈ e.val.source)
    (f : W → ℝ) (g : V → ℝ) (A : ℝ)
    (hf : ContDiffAt ℝ 2 f (P (e.val x))) (hg : ContDiffAt ℝ 2 g (e.val x))
    (hu : ∀ᶠ z in 𝓝 (e.val x), u (e.val.symm z) = ↑(normalExtension P N f g A z))
    (hL : (2 * ε) • metricMatrix b e (e.val x) ≤ metricMatrix a e (e.val x) +
      leviMatrix (fderiv ℝ (fderiv ℝ (normalExtension P N f g A)) (e.val x))) :
    UpperLeviAt b a (2 * ε) u x :=
  UpperLeviAt.of_regular_chart e hx fun _ ↦
    ⟨_, contDiffAt_normalExtension N hf hg, hu, hL⟩

assert_no_sorry normal_hessian
assert_no_sorry lineValue_levi_normal
assert_no_sorry normalExtension_restrict
assert_no_sorry exists_normal_domination
assert_no_sorry exists_normal_extension
assert_no_sorry exists_finite_normal_extension
assert_no_sorry UpperLeviAt.of_regular_chart

end KAWA.CT
