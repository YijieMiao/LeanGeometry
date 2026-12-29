module

import JetGlobal
import Mathlib.Util.AssertNoSorry

/-!
# Applying the global chart estimate

The application to an extension by zero tests the individual real and
imaginary entries used in the potential graph.
-/

namespace KAWA.Cutoff
open Set Filter ContinuousLinearMap
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal ENNReal Matrix.Norms.Elementwise Topology Manifold ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {n : ℕ} {ι : Type*} [Fintype ι] {α : ℝ≥0}
local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

assert_no_sorry exists_cutoff_global_bound

example (L : EU ≃L[ℝ] V) (x : EU) (r : ℝ≥0)
    (a e : Chart n X) {K : Set V} (hk : IsCompact K) (he : K ⊆ e.val.target)
    (hm : MapsTo L (Metric.closedBall x (r : ℝ)) a.val.target)
    {χ : EU → ℝ} (hχ : ContDiff ℝ 3 χ) (hs : tsupport χ ⊆ Metric.ball x (r : ℝ))
    (ha : α ≤ 1) :
    ∃ B : ℝ≥0, ∀ t ≤ (1 : ℝ≥0), ∀ C D : ℝ≥0, ∀ u : ℝ → EU → ℝ,
      IsParabolicC2On (cylinder x r t) u →
      eParabolicC2HolderGaugeOn α (cylinder x r t) u ≤ C →
      Controlled α D (cylinder x r t) (lower u) →
      ∀ v : ℝ → X → ℝ,
        (∀ τ ∈ Icc 0 (t : ℝ), ∀ y ∈ a.val.source,
          v τ y = χ (L.symm (a.val y)) * u τ (L.symm (a.val y))) →
        (∀ τ ∈ Icc 0 (t : ℝ), ∀ y ∉ a.val.source, v τ y = 0) →
        Controlled α (B * (C + D)) (parabolicCylinder (Icc 0 (t : ℝ)) K)
          (fun p ↦ chartLevi (v p.time) e p.space) :=
  exists_cutoff_global_bound L x r a e hk he hm hχ hs ha

private theorem component_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : F →L[ℝ] ℝ) :
    ∃ B : ℝ≥0, ∀ (A : Set (ParabolicPoint V)) (C : ℝ≥0) (f : ParabolicPoint V → F),
      Controlled α C A f → Controlled α (B * C) A (fun p ↦ T (f p)) := by
  refine ⟨2 * ‖T‖₊, ?_⟩
  intro A C f h
  have ht : Controlled α ‖T‖₊ A (fun _ ↦ T) := ⟨fun _ _ ↦ le_rfl, HolderWith.const⟩
  exact ht.apply h

open scoped Classical

example (L : EU ≃L[ℝ] V) (x : EU) (r : ℝ≥0)
    (a e : Chart n X) {K : Set V} (hk : IsCompact K) (he : K ⊆ e.val.target)
    (hm : MapsTo L (Metric.closedBall x (r : ℝ)) a.val.target)
    {χ : EU → ℝ} (hχ : ContDiff ℝ 3 χ) (hs : tsupport χ ⊆ Metric.ball x (r : ℝ))
    (ha : α ≤ 1)
    (i j : Fin n) :
    ∃ B : ℝ≥0, ∀ t ≤ (1 : ℝ≥0), ∀ C D : ℝ≥0, ∀ u : ℝ → EU → ℝ,
      IsParabolicC2On (cylinder x r t) u →
      eParabolicC2HolderGaugeOn α (cylinder x r t) u ≤ C →
      Controlled α D (cylinder x r t) (lower u) →
      let v := fun τ y ↦ if y ∈ a.val.source then
        χ (L.symm (a.val y)) * u τ (L.symm (a.val y)) else 0
      let A := parabolicCylinder (Icc 0 (t : ℝ)) K
      Controlled α (B * (C + D)) A (fun p ↦ (chartLevi (v p.time) e p.space i j).re) ∧
      Controlled α (B * (C + D)) A (fun p ↦ (chartLevi (v p.time) e p.space i j).im) := by
  let T : M →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j).comp
      (ContinuousLinearMap.proj i)
  obtain ⟨P, hP⟩ := component_bound (n := n) (α := α) (F := M) (Complex.reCLM.comp T)
  obtain ⟨Q, hQ⟩ := component_bound (n := n) (α := α) (F := M) (Complex.imCLM.comp T)
  obtain ⟨B, hB⟩ := exists_cutoff_global_bound L x r a e hk he hm hχ hs ha
  refine ⟨max P Q * B, ?_⟩
  intro t ht C D u hu hg hd v A
  have hv := hB t ht C D u hu hg hd v (fun _ _ _ hy ↦ ite_eq_left hy)
    (fun _ _ _ hy ↦ ite_eq_right hy)
  rw [mul_assoc]
  exact ⟨(hP _ _ _ hv).mono (Subset.refl _) (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (by positivity)), (hQ _ _ _ hv).mono (Subset.refl _)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end KAWA.Cutoff
