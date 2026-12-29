module

public import SectionLocalPull
public import LeanGeometry.KahlerRicciFlow.Noncollapse

/-!
# Endpoint integrals and singularities on holomorphic images

KAWA Theorem 4.5, pp. 28 and 30. A compact Kähler manifold parametrizing
an image in X has a well-defined integral of the pulled-back endpoint
class. Along the flow these top-power integrals are values of one polynomial,
including when the pullback degenerates at critical points of the map.
-/

public section
noncomputable section
namespace KAWA
open Filter Set Function
open scoped Manifold Topology ContDiff

set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {m n : ℕ} {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) Y] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ,Fin m → ℂ) ω Y] [IsManifold 𝓘(ℂ,Fin n → ℂ) ω X]
  [T2Space Y] [CompactSpace Y] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)} {b : ↥(closedForms m Y)}
  {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "P" => (Fin m → ℂ)
local notation "Q" => (Fin n → ℂ)
local notation "F" => C^ω⟮𝓘(ℂ,P), Y; 𝓘(ℂ,Q), X⟯

/-- The top-power integral along a fixed holomorphic map tends to the integral
of the pullback of any representative of the finite endpoint class. -/
theorem tendsto_pullback_volume_endpoint (hp : IsKahler p)
    (hw : IsKahlerRicciFlow p w T) (hT : 0 < T) (hb : IsKahler b) (f : F)
    (hα : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp) :
    Tendsto (fun t ↦ topPowerIntegral hb (holomorphicPull f (w t))) (𝓝[<] T)
      (𝓝 (topPowerIntegral hb (holomorphicPull f α))) := by
  let χ := -ricciVolume (kahlerVolume p hp)
  have hχ : classOf n X χ = -((2 * Real.pi) • firstChernClass p hp) := by
    unfold χ
    rw [map_neg,ricciVolume_class hp]
  obtain ⟨q,_,hq⟩ := topPowerIntegral_polynomial hb (holomorphicPull f p) (holomorphicPull f χ)
  have he (t : ℝ) (a : ↥(closedForms n X))
      (ha : classOf n X a = classOf n X p - (2 * Real.pi * t) • firstChernClass p hp) :
      q.eval t = topPowerIntegral hb (holomorphicPull f a) := by
    rw [hq]
    apply topPowerIntegral_eq_of_class_eq
    rw [map_add,map_smul,← holomorphicPullClass_apply,← holomorphicPullClass_apply,
      ← holomorphicPullClass_apply,← map_smul,← map_add,hχ,smul_neg,smul_smul,mul_comm t,
      ← sub_eq_add_neg,ha]
  rw [← he T α hα]
  apply ((q.continuous.tendsto T).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)] with t ht ht₀
  exact he t _ (hw.class_eq hp ⟨le_of_lt ht₀,ht⟩)

/-- The geometric vanishing criterion for an immersed point of a holomorphic
image. Vanishing is imposed only on the endpoint cohomology class. -/
theorem mem_singularitySet_of_endpoint_pullback_zero (hp : IsKahler p)
    (hw : IsKahlerRicciFlow p w T) (hT : 0 < T) (hb : IsKahler b) (f : F)
    (hα : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp)
    (hz : topPowerIntegral hb (holomorphicPull f α) = 0)
    {y : Y} (h : Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f y)) :
    f y ∈ singularitySet w T := by
  have ht := tendsto_pullback_volume_endpoint hp hw hT hb f hα
  rw [hz] at ht
  exact mem_singularitySet_of_pullback_volume_zero hp hw hT hb f ht h

end KAWA
