module

import YWeakLimit
import YCompact
import Mathlib.Util.AssertNoSorry

/-! Testing the complex Laplacian of an Arzelà–Ascoli limit. -/

open KAWA KAWA.Yau MeasureTheory DifferentialGeometry Filter
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

assert_no_sorry KAWA.Yau.weak_limit

example (hp : IsKahler p) (v : ℕ → FunR) (f : X → ℝ)
    (hf : Continuous f) (ht : TendstoUniformly (fun i ↦ ⇑(v i)) f atTop)
    (D : ℝ) (hb : ∀ i x, |metricTrace hp (ddC n X (v i)) x| ≤ D) :
    ∀ g : FunR, |∫ x, metricTrace hp (ddC n X g) x * f x ∂μ(hp)| ≤
      D * ∫ x, |g x| ∂μ(hp) :=
  weak_limit hp v f hf ht D hb

example (hp : IsKahler p) (v : ℕ → FunR) (he : Equicontinuous (fun i ↦ ⇑(v i)))
    (C D : ℝ) (hv : ∀ i x, |v i x| ≤ C)
    (hb : ∀ i x, |metricTrace hp (ddC n X (v i)) x| ≤ D) :
    ∃ (f : X → ℝ) (φ : ℕ → ℕ), Continuous f ∧ StrictMono φ ∧
      TendstoUniformly (fun i ↦ ⇑(v (φ i))) f atTop ∧
      ∀ g : FunR, |∫ x, metricTrace hp (ddC n X g) x * f x ∂μ(hp)| ≤
        D * ∫ x, |g x| ∂μ(hp) := by
  obtain ⟨f,φ,hf,hφ,ht⟩ := subseq_of_equicontinuous (fun i ↦ ⇑(v i))
    (fun i ↦ (v i).contMDiff.continuous) he C hv
  exact ⟨f,φ,hf,hφ,ht,weak_limit hp (v ∘ φ) f hf ht D (fun i ↦ hb (φ i))⟩
