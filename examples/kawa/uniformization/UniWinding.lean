import RiemannDynamics.Surface.WindingFunctionals

/-!
# Transporting the three winding characters along a homeomorphism

Only the topology of the polygon surface is used. On a source X with
an independently chosen complex structure, the continuous functions and
based loops are transported in opposite directions by a homeomorphism.
-/

noncomputable section
namespace KAWA.Uni
open RiemannDynamics
open scoped unitInterval
set_option maxHeartbeats 850000

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The winding of a loop is unchanged when both the loop and the
nonvanishing complex function are transported along a homeomorphism. -/
theorem winding_transport (e : X ≃ₜ Y) (y : Y) {f : Y → ℂ}
    (hf : Continuous f) (hn : ∀ z, f z ≠ 0) (γ : Path y y) :
    loopWinding (e.symm y) (hf.comp e.continuous) (fun x ↦ hn (e x))
      ⟦γ.map e.symm.continuous⟧ = loopWinding y hf hn ⟦γ⟧ := by
  rw [loopWinding_mk,loopWinding_mk]
  have h : ((γ.map e.symm.continuous).map (hf.comp e.continuous)).toContinuousMap =
      (γ.map hf).toContinuousMap := by
    ext t : 1
    exact congrArg f (e.apply_symm_apply (γ t))
  rw [h]

/-- Push a based loop class back to the chosen basepoint downstairs. -/
def loopMap (e : X ≃ₜ Y) (y : Y) (γ : Path.Homotopic.Quotient (e.symm y) (e.symm y)) :
    Path.Homotopic.Quotient y y :=
  (γ.map ⟨e,e.continuous⟩).cast (e.apply_symm_apply y).symm (e.apply_symm_apply y).symm

theorem loopMap_surjective (e : X ≃ₜ Y) (y : Y) : Function.Surjective (loopMap e y) := by
  intro γ
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  refine ⟨⟦p.map e.symm.continuous⟧,?_⟩
  have he : ((p.map e.symm.continuous).map e.continuous).cast
      (e.apply_symm_apply y).symm (e.apply_symm_apply y).symm = p := by
    ext t
    exact e.apply_symm_apply (p t)
  exact congrArg Path.Homotopic.Quotient.mk he

theorem loopMap_trans (e : X ≃ₜ Y) (y : Y)
    (a b : Path.Homotopic.Quotient (e.symm y) (e.symm y)) :
    loopMap e y (a.trans b) = (loopMap e y a).trans (loopMap e y b) := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective b
  apply congrArg Path.Homotopic.Quotient.mk
  change ((p.trans q).map e.continuous).cast (e.apply_symm_apply y).symm
    (e.apply_symm_apply y).symm = _
  rw [Path.map_trans]
  rfl

variable {g : ℕ} [NeZero g] (e : X ≃ₜ GenusSurface g) (hg : 2 ≤ g)

include hg

/-- Three continuous nonvanishing functions and three based loops
on X whose full winding matrix is the identity. -/
theorem genus_windings :
    ∃ γ : Fin 3 → Path (e.symm (vertexPoint g)) (e.symm (vertexPoint g)),
    ∃ w : Fin 3 → X → ℂ, ∃ hw : ∀ j, Continuous (w j),
      ∃ hw0 : ∀ j x, w j x ≠ 0,
      ∀ j j' : Fin 3,
        loopWinding (e.symm (vertexPoint g)) (hw j) (fun x ↦ hw0 j x) ⟦γ j'⟧ =
          if j = j' then 1 else 0 := by
  obtain ⟨w,hw,hn,he⟩ := exists_winding_functionals g hg
  refine ⟨fun j ↦ (edgeLoop g (![0,1,4] j)).map e.symm.continuous,
    fun j ↦ w j ∘ e,fun j ↦ (hw j).comp e.continuous,fun j x ↦ hn j (e x),?_⟩
  intro j k
  exact (winding_transport e _ (hw j) (hn j) _).trans (he j k)

/-- At the transported basepoint, the three periods jointly give an
additive surjection from loop classes to the integer lattice of rank three. -/
theorem genus_surjection :
    ∃ μ : Path.Homotopic.Quotient (e.symm (vertexPoint g)) (e.symm (vertexPoint g)) → (Fin 3 → ℤ),
      (∀ a b, μ (a.trans b) = μ a + μ b) ∧ Function.Surjective μ := by
  obtain ⟨μ,ha,hs⟩ := exists_pi1_surjection_zpow3 g hg
  refine ⟨μ ∘ loopMap e (vertexPoint g),?_,hs.comp (loopMap_surjective _ _)⟩
  intro a b
  rw [Function.comp_apply,loopMap_trans,ha]
  rfl

theorem genus_infinite :
    Infinite (Path.Homotopic.Quotient (e.symm (vertexPoint g)) (e.symm (vertexPoint g))) := by
  obtain ⟨γ,w,hw,hn,he⟩ := genus_windings e hg
  apply infinite_loopClasses_of_loopWinding_ne_zero _ (hw 0) (hn 0) ⟦γ 0⟧
  rw [he 0 0]
  simp

end KAWA.Uni
