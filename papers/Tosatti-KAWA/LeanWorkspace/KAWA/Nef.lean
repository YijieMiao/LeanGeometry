module

public import LeanWorkspace.KAWA.KahlerClass
public import LeanWorkspace.KAWA.FormOpen

/-!
# Openness of the Kähler cone, Lemma 2.2 and Corollary 2.3

We use the real module topology. It agrees with the usual topology on any
finite-dimensional Hausdorff real topological vector space. Openness is proved
without assuming any dimension bound on the cohomology space.
-/

public section
namespace KAWA
open Set
open scoped Manifold ContDiff

/-- The topology used below is the usual one whenever the space is finite dimensional. -/
theorem moduleTopology_eq_finite {E : Type*} [AddCommGroup E] [Module ℝ E]
    [τ : TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] [FiniteDimensional ℝ E] : moduleTopology ℝ E = τ := by
  let : IsModuleTopology ℝ E := isModuleTopologyOfFiniteDimensional
  exact (eq_moduleTopology ℝ E).symm

private theorem open_image_mkQ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Submodule ℝ E) (s : Set E) (hs : @IsOpen E (moduleTopology ℝ E) s) :
    @IsOpen _ (moduleTopology ℝ (E ⧸ p)) (p.mkQ '' s) := by
  let := moduleTopology ℝ E
  let := moduleTopology ℝ (E ⧸ p)
  let := ModuleTopology.continuousAdd ℝ E
  exact (IsModuleTopology.isOpenMap_of_surjective p.mkQ_surjective) s hs

variable (n : ℕ) (X : Type*) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

theorem isOpen_kahlerCone :
    @IsOpen _ (moduleTopology ℝ (H11 n X)) (kahlerCone n X : Set (H11 n X)) := by
  have h := open_image_mkQ (E := ↥(closedForms n X)) (ddC n X).range {a | IsKahler a}
    (isOpen_IsKahler n X)
  exact h

/-- A nef class is a point of the closure of the Kähler cone. -/
@[expose] def IsNef (a : H11 n X) : Prop :=
  a ∈ @closure _ (moduleTopology ℝ (H11 n X)) (kahlerCone n X : Set (H11 n X))

/-- KAWA Lemma 2.2, formula (2.1). The potential may depend on the tolerance. -/
theorem nef_iff (w a : ↥(closedForms n X)) (hw : IsKahler w) :
    IsNef n X (classOf n X a) ↔
      ∀ ε : ℝ, 0 < ε → ∃ φ : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯,
        IsKahler (a + ddC n X φ + ε • w) := by
  let := moduleTopology ℝ (H11 n X)
  let := IsModuleTopology.isTopologicalAddGroup ℝ (H11 n X)
  have hw' : classOf n X w ∈ kahlerCone n X := ⟨w, hw, rfl⟩
  unfold IsNef
  rw [mem_cone_closure_iff (isOpen_kahlerCone n X) hw']
  refine forall_congr' fun ε => forall_congr' fun _ => ?_
  rw [← map_smul, ← map_add, mem_kahlerCone_iff]
  exact exists_congr fun φ => by rw [add_right_comm]

/-- KAWA Corollary 2.3. Both arguments are classes, with no prescribed representatives. -/
theorem nef_add_kahler (α β : H11 n X) (hα : IsNef n X α) (hβ : β ∈ kahlerCone n X) :
    α + β ∈ kahlerCone n X := by
  let := moduleTopology ℝ (H11 n X)
  let := IsModuleTopology.isTopologicalAddGroup ℝ (H11 n X)
  exact add_mem_of_mem_cone_closure (isOpen_kahlerCone n X) hα hβ

end KAWA
