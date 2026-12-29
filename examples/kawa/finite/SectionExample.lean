module

public import SectionSurfaceNull
public import SectionExceptionalLimit
public import PlaneFormClass

/-!
# KAWA Example 4.2, pp. 27–28

The same initial metric, maximal time and flow realize the period calculation,
the null locus (including singular subvarieties), the singularity set, and
the local smooth limit.
-/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter Blowup
open scoped ContDiff Manifold Topology ENNReal ComplexOrder
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


theorem example_4_2 (p : ↥(closedForms 2 Surface)) (hp : IsKahler p)
    (h : classOf 2 Surface p = (4 : ℝ) • a - b) :
    letI := moduleTopology ℝ (H11 2 Surface)
    let T := 1 / (2 * Real.pi)
    let q := Plane.blowdownForm ((2 * Real.pi)⁻¹ • Plane.fubiniStudy)
    classOf 2 Surface q = a ∧
    a = (2 * Real.pi)⁻¹ • Plane.blowdownClass (classOf 2 Plane.Space Plane.fubiniStudy) ∧
    (∀ (f : Chart 2 Surface) z, z ∈ f.val.target → (metricMatrix q f z).PosSemidef) ∧
    surfaceNullLocus q = range exceptional ∧
    (∀ x : Surface, x ∈ range exceptional ↔
      ∃ A : Set Surface, IsIrreducibleAnalyticSubvariety (Fin 2 → ℂ) A ∧ A.Infinite ∧
        regularMass q A = 0 ∧ x ∈ A) ∧
    0 < T ∧ flowTime p = ENNReal.ofReal T ∧
    classOf 2 Surface (p - T • ricciForm p hp) = a ∧
    period false (p - T • ricciForm p hp) = 0 ∧
    topPowerIntegral hp (p - T • ricciForm p hp) = 1 ∧
    IsNefAndBig hp a ∧ a ∉ kahlerCone 2 Surface ∧
    ∃ w, IsForwardMaximal p w (ENNReal.ofReal T) ∧
      Tendsto (fun t ↦ classOf 2 Surface (w t)) (𝓝[<] T) (𝓝 a) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hp w t) ∧
      (∀ t ∈ Ico 0 T, period false (w t) = 1 - 2 * Real.pi * t) ∧
      Tendsto (fun t ↦ period false (w t)) (𝓝[<] T) (𝓝 0) ∧
      Tendsto (flowVol hp w) (𝓝[<] T) (𝓝 (1/2)) ∧
      (singularitySet w T).Nonempty ∧
      singularitySet w T = surfaceNullLocus q ∧
      IsIrreducibleAnalyticSubvariety (Fin 2 → ℂ) (singularitySet w T) ∧
      (∃ g : ↥(closedForms 2 offExceptional), OpenDomain.IsKahler g ∧
        SmoothTerminalOn offExceptional w T g) ∧
      (∃ r : ℝ, 0 < r ∧ a + r • firstChernClass p hp = classOf 2 Surface p ∧
        T = r / (2 * Real.pi)) := by
  let := moduleTopology ℝ (H11 2 Surface)
  intro T q
  have hq : q = (2 * Real.pi)⁻¹ • ambientForm := by
    unfold q
    rw [map_smul,Plane.blowdownForm_fubiniStudy]
  have he : surfaceNullLocus q = range exceptional := by rw [hq,null_a.2.1]
  obtain ⟨hT,ht,ha,hE,h2,hb,hk,w,hw,hc,hn,hp',hp0,hv,hs,hset,hlim,hr⟩ :=
    example_4_2_convergence p hp h
  refine ⟨hq.symm ▸ null_a.1,?_,?_,he,?_,hT,ht,ha,hE,h2,hb,hk,w,hw,hc,hn,hp',hp0,hv,hs,
    hset.trans he.symm,?_,hlim,hr⟩
  · rw [Plane.blowdownClass_fubiniStudy,a]
  · rw [hq]
    exact fun f _ hz ↦ normalized_ambient_semipositive f hz
  · intro x
    rw [← he]
    exact exists_congr fun A ↦ and_congr_right fun hA ↦ and_congr_left fun _ ↦
      hA.nontrivial_iff_infinite
  · rw [hset]
    exact exceptional_irreducible

end KAWA.Ruled
