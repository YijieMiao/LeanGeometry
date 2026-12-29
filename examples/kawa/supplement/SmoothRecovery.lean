module

public import UniformOperator
public import RecoverControl

/-!
# Smooth dependence of the transformed second derivatives

The estimate is in the operator norm of maps from a variation space to
the full scalar Hölder graph. Evaluation against a variation is therefore
jointly smooth in the shift and the variation.
-/

public section
namespace KAWA.LocalShift
open Set Filter LeanGeometry KAWA.Cutoff
open scoped Topology ContDiff NNReal
open DifferentialGeometry.Analysis.Schauder

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {α M : ℝ≥0}
local notation "J" => ((E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] ℝ)))

set_option maxHeartbeats 1000000

/-- The action on real jets is smooth in the full Hölder graph norm.
No continuity under translation of the jet field itself is required. -/
theorem exists_smooth_recovery (x : E) (r : ℝ≥0)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (ha : α ≤ 1)
    (W : Z → ParabolicPoint E → J)
    (hW : ∀ u, Controlled α (M * ‖u‖₊) (cylinder x r 1) (W u))
    (hadd : ∀ p ∈ cylinder x r 1, ∀ u v, W (u+v) p = W u p + W v p)
    (hsmul : ∀ p ∈ cylinder x r 1, ∀ (c : ℝ) u, W (c • u) p = c • W u p)
    (l : J →L[ℝ] ℝ) :
    let P := ↥(cylinder x r 1)
    let G := holderGraph (Prod.fst : P × P → P) Prod.snd
      (fun q => dist q.1 q.2 ^ (α : ℝ))
    ∃ A : E → Z →L[ℝ] ↥G, ContDiffAt ℝ ∞ A 0 ∧
      (∀ u, ContDiffAt ℝ ∞ (fun y : E × Z => A y.1 y.2) (0,u)) ∧
      ∀ᶠ a in 𝓝 0, ∀ u p, (A a u).val.1 p = l (recover χ a p.val.space (W u p.val)) := by
  intro P G
  let f : E → P → Z →ₗ[ℝ] ℝ := fun a p =>
    { toFun := fun u => l (recover χ a p.val.space (W u p.val))
      map_add' := fun u v => by rw [hadd p.val p.property u v,map_add,map_add]
      map_smul' := fun c u => by
        rw [hsmul p.val p.property c u,map_smul,map_smul]; rfl }
  obtain ⟨U,hU,ho,_,hd,hK⟩ := exists_recover_control hχ hc
  have h : ∃ A : E → Z →L[ℝ] ↥G, ∀ a ∈ U, ContDiffAt ℝ ∞ A a ∧
      ∀ u p, (A a u).val.1 p = f a p u := by
    apply holderGraph.exists_smooth_operator ho f
      (fun a ha p u => hd a ha p.val.space (W u p.val) l)
    intro k
    obtain ⟨K,hK,h⟩ := hK x r k
    refine ⟨K * ‖l‖ * M,by positivity,?_⟩
    intro a hU' u
    rw [mul_assoc (K * ‖l‖)]
    have hh := h α ha (hW u) l a hU'
    exact ⟨fun p => (hh p p).1,fun q => (hh q.1 q.2).2⟩
  obtain ⟨A,hA⟩ := h
  have hz := (hA 0 (mem_of_mem_nhds hU)).1
  refine ⟨A,hz,?_,?_⟩
  · intro u
    exact (hz.comp (0,u) contDiffAt_fst).clm_apply contDiffAt_snd
  · exact Filter.eventually_of_mem hU fun a ha => (hA a ha).2

end KAWA.LocalShift
