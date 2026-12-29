import UniProper
import UniAbelianCover
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-! # The free holomorphic action induced by a universal disk cover -/

noncomputable section
namespace KAWA.Uni
open Set Filter Topology TopologicalSpace RiemannDynamics KAWA.Disc
open scoped Manifold ContDiff Pointwise
local notation "V" => (Fin 1 → ℂ)
local notation "J" => 𝓘(ℂ,V)
local notation "C" => 𝓘(ℂ)
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
variable (x₀ : M) (E : Diffeomorph C C (PathCover x₀) ↥unitOpenDisk ω)
local notation "G" => (FundamentalGroup M x₀)ᵐᵒᵖ

/-- Precomposition by a loop is a left action of the opposite fundamental group. -/
@[instance_reducible] def diskAction : MulAction (FundamentalGroup M x₀)ᵐᵒᵖ Domain where
  smul g u := E (pathCoverDeck x₀ g.unop.toPath (E.symm u))
  one_smul u := by
    change E (pathCoverDeck x₀ (Path.Homotopic.Quotient.refl x₀) (E.symm u)) = u
    simp only [pathCoverDeck,Path.Homotopic.Quotient.refl_trans]
    exact E.apply_symm_apply u
  mul_smul g h u := by
    change E (pathCoverDeck x₀ (g.unop.toPath.trans h.unop.toPath) (E.symm u)) =
      E (pathCoverDeck x₀ g.unop.toPath
        (E.symm (E (pathCoverDeck x₀ h.unop.toPath (E.symm u)))))
    rw [E.symm_apply_apply]
    simp only [pathCoverDeck,Path.Homotopic.Quotient.trans_assoc]

theorem diskAction_free :
    letI := diskAction x₀ E
    IsCancelSMul G Domain := by
  let := diskAction x₀ E
  constructor
  intro g h u he
  have he' : pathCoverDeck x₀ g.unop.toPath (E.symm u) =
      pathCoverDeck x₀ h.unop.toPath (E.symm u) := E.injective he
  unfold pathCoverDeck at he'
  rw [PathCover.mk.injEq] at he'
  have he'' : g.unop.toPath.trans (E.symm u).cls =
      h.unop.toPath.trans (E.symm u).cls := eq_of_heq he'.2
  have eq := congrArg (fun p ↦ Path.Homotopic.Quotient.trans p (E.symm u).cls.symm) he''
  simp only [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at eq
  exact congrArg (fun a : Path.Homotopic.Quotient x₀ x₀ ↦
    MulOpposite.op (⟨a⟩ : FundamentalGroup M x₀)) eq

theorem diskAction_fibers :
    letI := diskAction x₀ E
    ∀ u v : Domain, pathCoverProj x₀ (E.symm u) = pathCoverProj x₀ (E.symm v) ↔
      ∃ g : G, g • u = v := by
  let := diskAction x₀ E
  intro u v
  rw [pathCoverProj_eq_iff_deck]
  constructor
  · rintro ⟨γ,hγ⟩
    refine ⟨MulOpposite.op (⟨γ⟩ : FundamentalGroup M x₀),?_⟩
    change E (pathCoverDeck x₀ γ (E.symm u)) = v
    rw [hγ,E.apply_symm_apply]
  · rintro ⟨γ,hγ⟩
    exact ⟨γ.unop.toPath,E.injective (hγ.trans (E.apply_symm_apply v).symm)⟩

variable [IsManifold C ω M]

theorem diskAction_analytic :
    letI := diskAction x₀ E
    ∀ g : G, DifferentiableOn ℂ (Disc.action g) (Metric.ball (0 : ℂ) 1) := by
  let := diskAction x₀ E
  intro g
  obtain ⟨d,hd⟩ := exists_pathCoverDeck_diffeomorph x₀ g.unop.toPath
  let F := (E.symm.trans d).trans E
  apply (diskExtend_diff F.contMDiff).congr
  intro z hz
  let u : ↥unitOpenDisk := ⟨z,hz⟩
  rw [action_apply G g u, diskExtend_apply F u]
  change (E (pathCoverDeck x₀ g.unop.toPath (E.symm u))).val = (E (d (E.symm u))).val
  rw [hd]

theorem diskAction_proper [T2Space M] :
    letI := diskAction x₀ E
    ProperlyDiscontinuousSMul G Domain := by
  let := diskAction x₀ E
  let := diskAction_free x₀ E
  let := continuous_action G (diskAction_analytic x₀ E)
  exact proper_cover G (pathCoverProj x₀ ∘ E.symm)
    ((pathCoverProj_isCoveringMap x₀).isLocalHomeomorph.comp
      E.symm.toHomeomorph.isLocalHomeomorph) (diskAction_fibers x₀ E)

end KAWA.Uni
