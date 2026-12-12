module

public import LeanWorkspace.KAWA.GlobalPotential
public import LeanWorkspace.KAWA.PositiveForms
public import LeanWorkspace.KAWA.ChartMaximum
public import LeanWorkspace.KAWA.ConeTime
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Abel

/-! # Classes of closed real (1,1) forms and the Kähler cone -/

public section
namespace KAWA
open Set
open scoped Manifold ContDiff Pointwise
noncomputable section

variable (n : ℕ) (X : Type*) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- A real quotient with the ambient additive group fixed before elaborating
the submodule. This avoids an instance diamond for alternating maps. -/
abbrev RealQuotient {E : Type*} [AddCommGroup E] [Module ℝ E] (p : Submodule ℝ E) := E ⧸ p

/-- The real (1,1) quotient of §2.1, before identifying it with a de Rham subspace. -/
abbrev H11 := RealQuotient (E := ↥(closedForms n X)) (ddC n X).range

/-- The bracket map in the notes. -/
abbrev classOf := Submodule.mkQ (R := ℝ) (M := ↥(closedForms n X)) (ddC n X).range

omit [T2Space X] [CompactSpace X] in
/-- Equality of two classes uses a single globally smooth real potential. -/
theorem class_eq_iff (a b : ↥(closedForms n X)) :
    classOf n X a = classOf n X b ↔
      ∃ φ : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯, a = b + ddC n X φ := by
  change Submodule.Quotient.mk a = (Submodule.Quotient.mk b : H11 n X) ↔ _
  rw [Submodule.Quotient.eq, LinearMap.mem_range]
  exact exists_congr fun φ => by rw [eq_comm, sub_eq_iff_eq_add, add_comm]

/-- The Kähler cone consists of precisely the classes of positive representatives. -/
@[expose] def kahlerCone : ConvexCone ℝ (H11 n X) where
  carrier := classOf n X '' {a | IsKahler a}
  smul_mem' := by
    rintro c hc _ ⟨a, ha, rfl⟩
    exact ⟨c • a, IsKahler.smul ha hc, map_smul _ _ _⟩
  add_mem' := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a + b, IsKahler.add ha hb, map_add _ _ _⟩

theorem mem_kahlerCone_iff (a : ↥(closedForms n X)) :
    classOf n X a ∈ kahlerCone n X ↔
      ∃ φ : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯, IsKahler (a + ddC n X φ) := by
  constructor
  · rintro ⟨b, hb, h⟩
    obtain ⟨φ, rfl⟩ := (class_eq_iff n X b a).mp h
    exact ⟨φ, hb⟩
  · rintro ⟨φ, hp⟩
    exact ⟨_, hp, (class_eq_iff n X _ _).mpr ⟨φ, rfl⟩⟩

/-- A globally strictly plurisubharmonic function cannot exist in positive
dimension on a nonempty compact complex manifold. -/
theorem not_kahler_ddC [Nonempty X] (hn : 0 < n)
    (φ : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯) : ¬ IsKahler (ddC n X φ) := by
  intro h
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty φ.contMDiff.continuous.continuousOn
  let e : Chart n X := ⟨chartAt (Fin n → ℂ) x, chart_mem_atlas _ _⟩
  have hz := e.val.map_source (show x ∈ e.val.source from mem_chart_source _ x)
  let v : Fin n → ℂ := fun _ => 1
  have hv : v ≠ 0 := fun heq => one_ne_zero (congrFun heq (⟨0, hn⟩ : Fin n))
  have hp := h e (e.val x) hz v hv
  rw [ddC_apply φ e hz] at hp
  exact hp.not_ge ((smooth_maximum φ.contMDiff
    (hx.isLocalMax Filter.univ_mem)).2.1 v)

/-- Exact boundary of the disjointness assertion on p. 4, including the
empty and zero-dimensional cases. -/
theorem zero_mem_kahlerCone_iff :
    (0 : H11 n X) ∈ kahlerCone n X ↔ IsEmpty X ∨ n = 0 := by
  rw [← map_zero (classOf n X), mem_kahlerCone_iff]
  simp only [zero_add]
  constructor
  · rintro ⟨φ, hp⟩
    by_cases hx : Nonempty X
    · exact Or.inr (Nat.eq_zero_of_not_pos fun hn => not_kahler_ddC n X hn φ hp)
    · exact Or.inl (not_nonempty_iff.mp hx)
  · intro h
    refine ⟨0, ?_⟩
    intro e z hz v hv
    rcases h with hx | hn
    · exact isEmptyElim (e.val.symm z)
    · subst n
      exact (hv (funext fun i => Fin.elim0 i)).elim

theorem kahlerCone_disjoint_neg_iff :
    Disjoint (kahlerCone n X : Set (H11 n X)) (-(kahlerCone n X : Set (H11 n X))) ↔
      Nonempty X ∧ 0 < n := by
  have h0 : Disjoint (kahlerCone n X : Set (H11 n X)) (-(kahlerCone n X : Set (H11 n X))) ↔
      (0 : H11 n X) ∉ kahlerCone n X := by
    rw [Set.disjoint_left]
    constructor
    · intro h hz
      exact h hz (show -(0 : H11 n X) ∈ kahlerCone n X by rwa [neg_zero])
    · intro h a ha hb
      have hmem := (kahlerCone n X).add_mem ha (show -a ∈ kahlerCone n X from hb)
      rw [add_neg_cancel] at hmem
      exact h hmem
  rw [h0, zero_mem_kahlerCone_iff, not_or, not_isEmpty_iff, Nat.pos_iff_ne_zero]

end
end KAWA
