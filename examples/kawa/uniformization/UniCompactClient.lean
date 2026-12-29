import UniCompact
import SphereTransport
import Mathlib.Util.AssertNoSorry

/-! # Compact-domain conversion and the finite extinction conclusion -/

noncomputable section
namespace KAWA.Uni
open Set Filter IsManifold
open scoped Topology Manifold ContDiff
local notation "V" => (Fin 1 → ℂ)
local notation "J" => 𝓘(ℂ,V)
local notation "C" => 𝓘(ℂ)
set_option maxHeartbeats 1100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open TopologicalSpace
local notation "P" => OnePoint ℂ

example {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [CompactSpace M] [Nonempty M] [IsManifold C ω M]
    (h : ∃ U : Opens P, Nonempty (Diffeomorph C C M ↥U ω)) :
    Nonempty (Diffeomorph C C M P ω) := compact_open_sphere h

example : Nonempty (Diffeomorph C C P P ω) := by
  obtain ⟨g⟩ := RiemannDynamics.nonempty_diffeomorph_top P
  exact compact_open_sphere ⟨⊤,⟨g.symm⟩⟩

example {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    [CompactSpace M] [Nonempty M] [T2Space M] [IsManifold J ω M]
    (h : letI := scalarCharted M
         ∃ U : Opens P, Nonempty (Diffeomorph C C M ↥U ω))
    (p : ↥(closedForms 1 M)) (hp : IsKahler p) :
    ∃ (g : Diffeomorph J J M P ω) (r : ℝ), 0 < r ∧
      classOf 1 M p = r • classOf 1 M (biholoPull g Sphere.fubiniStudy) ∧
      flowTime p = ENNReal.ofReal (r/2) ∧
      ∃ w, IsForwardMaximal p w (ENNReal.ofReal (r/2)) ∧
        Tendsto (flowVol hp w) (𝓝[<] (r/2)) (𝓝 0) := by
  obtain ⟨g⟩ := compact_vector_sphere h
  obtain ⟨_,_,_,_,_,_,r,hr,hp',_,_,_,ht,_,w,hw,_,hl⟩ := projective_line_transport g hp
  exact ⟨g,r,hr,hp',ht,w,hw,hl⟩

assert_no_sorry KAWA.Uni.compact_open_sphere
assert_no_sorry KAWA.Uni.compact_vector_sphere
#print axioms KAWA.Uni.compact_open_sphere
#print axioms KAWA.Uni.compact_vector_sphere

end KAWA.Uni
