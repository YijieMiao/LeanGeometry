import UniAbelianCover
import UniAbelianTorus
import RiemannDynamics.Uniformization.Perron.PathCover
import RiemannDynamics.Uniformization.SphereManifold

/-! # Genus-one exclusions for the universal path cover

Use the path-cover construction of Will (Ziang) Li's RiemannDynamics.
A homeomorphism to the torus is sufficient for both exclusions and may
have no regularity with respect to the given complex analytic atlas.
-/

noncomputable section
namespace KAWA.Uni

open Set RiemannDynamics
open scoped Manifold ContDiff
local notation "J" => 𝓘(ℂ)
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

theorem noncompact_path_cover [T2Space X] (x : X)
    (h : Infinite (Path.Homotopic.Quotient x x)) : NoncompactSpace (PathCover x) := by
  refine ⟨fun hu ↦ ?_⟩
  let F := pathCoverProj x ⁻¹' {x} ∩ (univ : Set (PathCover x))
  have hF : F.Finite := finite_fiber_inter_compact x hu x
  let ι : Path.Homotopic.Quotient x x → ↥F :=
    fun γ ↦ ⟨⟨x,γ⟩,rfl,trivial⟩
  have hi : Function.Injective ι := by
    intro γ δ he
    have hd : (⟨x,γ⟩ : PathCover x) = ⟨x,δ⟩ := congrArg Subtype.val he
    exact eq_of_heq (PathCover.mk.inj hd).2
  let : Finite ↥F := hF
  let : Finite (Path.Homotopic.Quotient x x) := Finite.of_injective ι hi
  exact h.false

theorem path_cover_no_compact [T2Space X] {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] [CompactSpace Y] (x : X) (h : Infinite (Path.Homotopic.Quotient x x)) :
    ¬ Nonempty (Diffeomorph J J (PathCover x) Y ω) := by
  rintro ⟨e⟩
  let : NoncompactSpace (PathCover x) := noncompact_path_cover x h
  let : CompactSpace (PathCover x) := e.symm.toHomeomorph.compactSpace
  exact noncompact_univ (PathCover x) isCompact_univ

theorem torus_no_sphere (e : X ≃ₜ Circle × Circle) (x : X) :
    ¬ Nonempty (Diffeomorph J J (PathCover x) (OnePoint ℂ) ω) := by
  let : T2Space X := e.symm.t2Space
  exact path_cover_no_compact x (torus_loops_infinite e x)

variable [IsManifold J ω X]

theorem path_cover_no_disk [CompactSpace X] [PathConnectedSpace X] (x : X)
    (hc : ∀ γ δ : Path.Homotopic.Quotient x x, γ.trans δ = δ.trans γ) :
    ¬ Nonempty (Diffeomorph J J (PathCover x) ↥unitOpenDisk ω) := by
  rintro ⟨e⟩
  choose deck hdeck using exists_pathCoverDeck_diffeomorph x
  have hs : Function.Surjective (pathCoverProj x) := fun y ↦
    ⟨⟨y, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)⟩,rfl⟩
  refine no_abelian_disk_cover (pathCoverProj x)
    ((pathCoverProj_isCoveringMap x).isQuotientMap hs) deck ?_ ?_ e
  · intro y z he
    obtain ⟨γ,hγ⟩ := pathCoverDeck_transitive x y z he
    exact ⟨γ,(hdeck γ y).trans hγ⟩
  · intro γ δ y
    simp only [hdeck,pathCoverDeck]
    rw [← Path.Homotopic.Quotient.trans_assoc,hc γ δ,Path.Homotopic.Quotient.trans_assoc]

theorem torus_no_disk (e : X ≃ₜ Circle × Circle) (x : X) :
    ¬ Nonempty (Diffeomorph J J (PathCover x) ↥unitOpenDisk ω) := by
  let : CompactSpace X := e.symm.compactSpace
  let : PathConnectedSpace X := e.symm.pathConnectedSpace
  exact path_cover_no_disk x (torus_loops_commute e x)

end KAWA.Uni
