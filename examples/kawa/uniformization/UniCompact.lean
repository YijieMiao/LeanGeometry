import UniSphere
import RiemannDynamics.Uniformization.HolomorphicEquiv

/-!
# The compact case of uniformization from a spherical domain

A nonempty compact open subset of the Riemann sphere is clopen and
hence the entire sphere. This step starts with a supplied spherical
domain realization and uses no connectivity hypothesis on the source.
-/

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

local notation "P" => OnePoint ℂ
open TopologicalSpace

theorem compact_open_sphere {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [CompactSpace M] [Nonempty M] [IsManifold C ω M]
    (h : ∃ U : Opens P, Nonempty (Diffeomorph C C M ↥U ω)) :
    Nonempty (Diffeomorph C C M P ω) := by
  obtain ⟨U,⟨g⟩⟩ := h
  have hu : (U : Set P).Nonempty :=
    ⟨g (Classical.arbitrary M),(g (Classical.arbitrary M)).property⟩
  have hc : IsCompact (U : Set P) := isCompact_iff_compactSpace.mpr g.toHomeomorph.compactSpace
  have ht : U = ⊤ :=
    SetLike.coe_injective ((isClopen_iff.mp ⟨hc.isClosed,U.isOpen⟩).resolve_left hu.ne_empty)
  subst U
  obtain ⟨f⟩ := RiemannDynamics.nonempty_diffeomorph_top P
  exact ⟨g.trans f⟩

theorem compact_vector_sphere {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    [CompactSpace M] [Nonempty M] [IsManifold J ω M]
    (h : letI := scalarCharted M
         ∃ U : Opens P, Nonempty (Diffeomorph C C M ↥U ω)) :
    Nonempty (Diffeomorph J J M P ω) := by
  let := scalarCharted M
  let : IsManifold C ω M := scalarManifold M
  exact convertSphere_nonempty (compact_open_sphere h)

end KAWA.Uni
