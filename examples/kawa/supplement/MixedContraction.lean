module

public import FrameCovariance
public import MixedExpansion
public import ContractionSum

/-!
# Coordinate formula for the mixed Hermitian norm

Tosatti, KAWA §2.3, p. 8. The inverse Hermitian matrix contracts
a holomorphic slot and its conjugate in one order, and an
antiholomorphic slot in the opposite order. This formula applies
to the two form slots as well as every covariant derivative slot.
-/

public section
noncomputable section
namespace KAWA.RealChart
open Complex Matrix
open scoped ComplexConjugate Manifold ContDiff Matrix.Norms.Elementwise
variable {m n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "Ten" => V [×m]→L[ℝ] ℝ

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

/-- Components of the given type in the standard complex coordinates. -/
@[expose] def coordinateComponent (σ : Fin m → Bool) (T : Ten) (a : Fin m → Fin n) : ℂ :=
  mixedComponent (chartJ n) σ T (fun i ↦ Pi.single (a i) 1)

/-- Squared norm as an inverse-matrix contraction, with an independent
pair of indices for every slot. -/
@[expose] def hermitianContraction (G : Matrix (Fin n) (Fin n) ℂ)
    (σ : Fin m → Bool) (f : (Fin m → Fin n) → ℂ) : ℂ :=
  ∑ a, ∑ b, (∏ i, if σ i then G⁻¹ (a i) (b i) else G⁻¹ (b i) (a i)) * f a * conj (f b)

theorem mixedNorm_sq_eq_contraction (g : ↥(closedForms n X)) (c : Chart n X)
    {z : V} (hz : z ∈ c.val.target) (hp : ∀ v ≠ 0, 0 < chartMetric g c z v v)
    (σ : Fin m → Bool) (T : Ten) :
    ((mixedNorm (chartMetric g c z) (chartJ n) σ T ^ 2 : ℝ) : ℂ) =
      hermitianContraction (metricMatrix g c z) σ (coordinateComponent σ T) := by
  obtain ⟨e,he⟩ := exists_metric_frame (chartMetric_symm g c hz) hp
  rw [mixedNorm_eq hp e he,mixedFrameNorm,Real.sq_sqrt
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  let u := fun i j k ↦ twist (σ i) (e j k)
  have hc (i : Fin m) (a b : Fin n) :
      (∑ j, u i j a * conj (u i j b)) =
        if σ i then (metricMatrix g c z)⁻¹ a b else (metricMatrix g c z)⁻¹ b a := by
    unfold u twist
    cases σ i
    · simp only [Bool.false_eq_true,ite_false,starRingEnd_self_apply]
      rw [← frame_covariance g c e he]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · simpa using frame_covariance g c e he a b
  have hh := product_contraction u (coordinateComponent σ T)
  simp_rw [hc] at hh
  refine Eq.trans ?_ hh
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mixedComponent_expansion]
  rfl

end KAWA.RealChart

namespace KAWA.OpenDomain
open RealChart
open scoped Manifold ContDiff Matrix.Norms.Elementwise
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] {b : ↥(closedForms n X)}

/-- The quantity inside the supremum in §2.3, squared, in any chart. -/
theorem mixedSize_sq_eq_contraction (hb : IsKahler b) (g : ↥(closedForms n X)) (p q : ℕ)
    (e : Chart n X) {x : X} (he : x ∈ e.val.source) :
    ((mixedSize b g p q x ^ 2 : ℝ) : ℂ) =
      hermitianContraction (metricMatrix b e (e.val x)) (formSlots p q)
        (coordinateComponent (formSlots p q)
          (covariantJet (christoffel (chartMetric b e)) (chartForm g e) (p+q) (e.val x))) := by
  rw [mixedSize_eq hb g p q e he]
  have hz := e.val.map_source he
  exact mixedNorm_sq_eq_contraction b e hz
    (fun v hv ↦ by rw [chartMetric_apply b e hz]; exact hb e _ hz v hv) _ _

end KAWA.OpenDomain
