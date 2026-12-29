module

import SectionCollapseExamples
import Mathlib.Util.AssertNoSorry

/-! # Independent clients for the p. 36 assertion and its applications -/

noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {a₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "V" => (Fin n → ℂ)
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example (h : IsKahler a₀) (ht : 0 < T) {W : Set X} (ho : IsOpen W)
    (hn : W.Nonempty) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ℝ → ↥(closedForms n X)) (hv : IsKahlerRicciFlow a₀ v T),
      (∀ s (hs : s ∈ Ico 0 T), ∀ y ∈ W, scalarCurvature (v s) (hv.2.2.choose s hs) y ≤ K) →
      ∀ s ∈ Ico 0 T, C⁻¹ ≤ flowVol h v s :=
  volume_lower_of_local_scalar_upper h ht ho hn K

example (h : IsKahler a₀) (ht : 0 < T) (hf : IsKahlerRicciFlow a₀ w T)
    (hc : ¬ ∃ D : ℝ, 0 < D ∧ ∀ s ∈ Ico 0 T, D⁻¹ ≤ flowVol h w s) :
    ∀ y : X, ∀ W ∈ 𝓝 y, ∀ r < T, ∀ K : ℝ, ∃ (s : ℝ) (hs : s ∈ Ico 0 T), r < s ∧
      ∃ z ∈ W, K < scalarCurvature (w s) (hf.2.2.choose s hs) z :=
  collapsed_scalar_unbounded_near h ht hf hc

example (h : IsKahler a₀) (ht : 0 < T) (hf : IsKahlerRicciFlow a₀ w T)
    (hc : ¬ ∃ D : ℝ, 0 < D ∧ ∀ s ∈ Ico 0 T, D⁻¹ ≤ flowVol h w s) :
    singularitySet w T = Set.univ :=
  singularitySet_eq_univ_of_collapse h ht hf hc

example (h : IsKahler a₀) (hf : IsForwardMaximal a₀ w (ENNReal.ofReal T))
    (hc : ¬ ∃ D : ℝ, 0 < D ∧ ∀ s ∈ Ico 0 T, D⁻¹ ≤ flowVol h w s) :
    IsNef n X (classOf n X a₀ - (2 * Real.pi * T) • firstChernClass a₀ h) ∧
      ¬ IsNefAndBig h (classOf n X a₀ - (2 * Real.pi * T) • firstChernClass a₀ h) ∧
      (∀ β : ↥(closedForms n X),
        classOf n X β = classOf n X a₀ - (2 * Real.pi * T) • firstChernClass a₀ h →
        topPowerIntegral h β = 0) ∧
      Tendsto (flowVol h w) (𝓝[<] T) (𝓝 0) ∧ singularitySet w T = Set.univ :=
  collapsed_finite_time h hf hc

example (h : IsKahler a₀) (hf : IsForwardMaximal a₀ w (ENNReal.ofReal T)) :
    (¬ ∃ D : ℝ, 0 < D ∧ ∀ s ∈ Ico 0 T, D⁻¹ ≤ flowVol h w s) ↔
      Tendsto (flowVol h w) (𝓝[<] T) (𝓝 0) :=
  collapsed_iff_volume_tendsto_zero h hf

example (h : IsKahler a₀) (hf : IsForwardMaximal a₀ w (ENNReal.ofReal T))
    (hl : Tendsto (flowVol h w) (𝓝[<] T) (𝓝 0)) (x : X) :
    ¬ ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ico 0 T, ∀ (e : Chart n X) (z : V), z ∈ e.val.target →
        e.val.symm z ∈ U → curvatureNorm (w t) e z ≤ C := by
  have hx : x ∈ singularitySet w T := by
    rw [(collapsed_finite_time h hf ((collapsed_iff_volume_tendsto_zero h hf).mpr hl)).2.2.2.2]
    exact mem_univ _
  exact hx.2

local notation "P" => OnePoint ℂ
local notation "J" => 𝓘(ℂ, Fin 1 → ℂ)

example {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin 1 → ℂ) Y]
    [IsManifold J ω Y] [T2Space Y] [CompactSpace Y]
    (g : Diffeomorph J J Y P ω) {q : ↥(closedForms 1 Y)} (h : IsKahler q) :
    let S := kahlerMetricVolume h / (4 * Real.pi)
    (∃ v, IsForwardMaximal q v (ENNReal.ofReal S)) ∧
      ∀ (σ : ℝ≥0∞) u, IsForwardMaximal q u σ →
        σ = ENNReal.ofReal S ∧ singularitySet u S = Set.univ :=
  projective_line_collapse g h

example (q : ↥(closedForms 1 P)) (h : IsKahler q) :
    let S := kahlerMetricVolume h / (4 * Real.pi)
    ∃ v, IsForwardMaximal q v (ENNReal.ofReal S) ∧ singularitySet v S = univ := by
  obtain ⟨⟨v,hv⟩,hu⟩ := projective_line_collapse (Diffeomorph.refl J P ω) h
  exact ⟨v,hv,(hu _ v hv).2⟩

open SphereProduct in
example (q : ↥(closedForms 2 (P × P))) (h : IsKahler q) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ classOf 2 (P × P) q =
      x • classOf 2 (P × P) (fsPull 0) + y • classOf 2 (P × P) (fsPull 1) ∧
      let S := min (x/2) (y/2)
      (∃ v, IsForwardMaximal q v (ENNReal.ofReal S)) ∧
        ∀ (σ : ℝ≥0∞) u, IsForwardMaximal q u σ →
          σ = ENNReal.ofReal S ∧ singularitySet u S = Set.univ :=
  product_collapse q h

open Ruled in
example (q : ↥(closedForms 2 Surface)) (h : IsKahler q)
    {r s : ℝ} (he : classOf 2 Surface q = r • a + s • b) (hc : r ≤ -3*s) :
    let S := (r+s)/(4*Real.pi)
    (∃ v, IsForwardMaximal q v (ENNReal.ofReal S)) ∧
      ∀ (σ : ℝ≥0∞) u, IsForwardMaximal q u σ →
        σ = ENNReal.ofReal S ∧ singularitySet u S = Set.univ :=
  blowup_collapse q h he hc

assert_no_sorry volume_lower_of_local_scalar_upper
#print axioms volume_lower_of_local_scalar_upper
assert_no_sorry collapsed_scalar_unbounded_near
#print axioms collapsed_scalar_unbounded_near
assert_no_sorry singularitySet_eq_univ_of_collapse
#print axioms singularitySet_eq_univ_of_collapse
assert_no_sorry collapsed_finite_time
#print axioms collapsed_finite_time
assert_no_sorry collapsed_iff_volume_tendsto_zero
#print axioms collapsed_iff_volume_tendsto_zero
assert_no_sorry projective_line_collapse
#print axioms projective_line_collapse
assert_no_sorry SphereProduct.product_collapse
#print axioms SphereProduct.product_collapse
assert_no_sorry Ruled.blowup_collapse
#print axioms Ruled.blowup_collapse

end KAWA
