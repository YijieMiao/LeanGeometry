module

public import LeanWorkspace.KAWA.ExactForms
public import LeanWorkspace.KAWA.Pluriharmonic
public import LeanWorkspace.KAWA.PositiveForms

/-!
# The connectedness convention in KAWA Lemma 2.1

The printed single-constant uniqueness fails on the two-point complex
manifold. In any dimension the same obstruction occurs on the disjoint
union of two copies of a nonempty compact Kähler manifold.
-/

public section
namespace KAWA
open Set Filter Topology
open scoped Manifold ContDiff

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
local notation "FunR(" m ", " Y ")" => C^∞⟮𝓘(ℝ, V(m)), Y; ℝ⟯

private theorem zero_form_counterexample [IsManifold 𝓘(ℂ, V(n)) ω X]
    {s : Set X} (hs : IsClopen s) {x y : X} (hx : x ∈ s) (hy : y ∉ s) :
    IsExactForm (0 : ↥(closedForms n X)) ∧
    (∃ v : FunR(n, X), ddC n X v = 0 ∧ v x = 1 ∧ v y = 0) ∧
    ¬ ∃ u : FunR(n, X), ddC n X u = 0 ∧ ∀ v : FunR(n, X), ddC n X v = 0 →
      ∃ c : ℝ, ∀ z, v z = u z + c := by
  classical
  let f := fun z ↦ if z ∈ s then (1 : ℝ) else 0
  have hf (z : X) : ∀ᶠ p in 𝓝 z, f p = f z := by
    by_cases hz : z ∈ s
    · filter_upwards [hs.isOpen.eventually_mem hz] with p hp
      simp only [f,ite_eq_left hp,ite_eq_left hz]
    · filter_upwards [hs.isClosed.isOpen_compl.eventually_mem hz] with p hp
      simp only [f,ite_eq_right (show p ∉ s from hp),ite_eq_right hz]
  let v : FunR(n, X) := ⟨f,fun z ↦ (contMDiffAt_const (c := f z)).congr_of_eventuallyEq (hf z)⟩
  have hv := ddC_zero_of_locally_constant v hf
  have hvx : v x = 1 := ite_eq_left hx
  have hvy : v y = 0 := ite_eq_right hy
  refine ⟨?_,⟨v,hv,hvx,hvy⟩,?_⟩
  · rw [← hv]
    exact isExactForm_ddC v
  rintro ⟨u,hu,h⟩
  obtain ⟨c,hc⟩ := h (u + v) (by rw [map_add,hu,hv,add_zero])
  have he (p : X) : v p = c := add_left_cancel (show u p + v p = u p + c from hc p)
  exact one_ne_zero (hvx.symm.trans ((he x).trans ((he y).symm.trans hvy)))

/-- An actual compact complex manifold and an exact form for which there
is no potential having the uniqueness property as printed. -/
theorem ddbar_two_point_counterexample :
    letI : ChartedSpace V(0) (Fin 2) := ChartedSpace.ofDiscreteTopology
    letI : IsManifold 𝓘(ℂ, V(0)) ω (Fin 2) := IsManifold.of_discreteTopology _
    IsKahler (0 : ↥(closedForms 0 (Fin 2))) ∧ IsExactForm (0 : ↥(closedForms 0 (Fin 2))) ∧
    (∃ v : FunR(0, Fin 2), ddC 0 (Fin 2) v = 0 ∧ v 0 = 1 ∧ v 1 = 0) ∧
    ¬ ∃ u : FunR(0, Fin 2), ddC 0 (Fin 2) u = 0 ∧
      ∀ v : FunR(0, Fin 2), ddC 0 (Fin 2) v = 0 →
        ∃ c : ℝ, ∀ x, v x = u x + c := by
  let : ChartedSpace V(0) (Fin 2) := ChartedSpace.ofDiscreteTopology
  let : IsManifold 𝓘(ℂ, V(0)) ω (Fin 2) := IsManifold.of_discreteTopology _
  refine ⟨?_,zero_form_counterexample (n := 0) (x := (0 : Fin 2)) (y := 1)
    (isClopen_discrete {0}) rfl (by decide)⟩
  intro e z hz v hv
  exact (hv (funext fun i ↦ Fin.elim0 i)).elim

section Sum

private theorem choose_base (e : Chart n (X ⊕ X)) :
    ∃ f : Chart n X, e.val = f.val.lift_openEmbedding IsOpenEmbedding.inl ∨
      e.val = f.val.lift_openEmbedding IsOpenEmbedding.inr := by
  rcases ChartedSpace.mem_atlas_sum e.property with ⟨f,hf,h⟩ | ⟨f,hf,h⟩
  · exact ⟨⟨f,hf⟩,Or.inl h⟩
  · exact ⟨⟨f,hf⟩,Or.inr h⟩

private noncomputable def baseChart (e : Chart n (X ⊕ X)) : Chart n X := (choose_base e).choose

private theorem base_target (e : Chart n (X ⊕ X)) :
    e.val.target = (baseChart e).val.target := by
  rcases (choose_base e).choose_spec with h | h <;> rw [h] <;> rfl

private theorem base_overlap (e f : Chart n (X ⊕ X)) {z : V(n)}
    (hx : e.val.symm z ∈ f.val.source) :
    (baseChart e).val.symm z ∈ (baseChart f).val.source ∧
      f.val ∘ e.val.symm = (baseChart f).val ∘ (baseChart e).val.symm := by
  rcases (choose_base e).choose_spec with he | he <;>
    rcases (choose_base f).choose_spec with hf | hf <;>
    rw [he,hf] at hx ⊢
  · exact ⟨by simpa [baseChart] using hx,funext fun p ↦
      OpenPartialHomeomorph.lift_openEmbedding_apply _ IsOpenEmbedding.inl⟩
  · simp at hx
  · simp at hx
  · exact ⟨by simpa [baseChart] using hx,funext fun p ↦
      OpenPartialHomeomorph.lift_openEmbedding_apply _ IsOpenEmbedding.inr⟩

private theorem doubled_closed (w : ↥(closedForms n X)) :
    (fun e ↦ w.val (baseChart e)) ∈ closedForms n (X ⊕ X) := by
  refine ⟨?_,?_,?_⟩
  · intro e z hz
    rw [base_target] at hz
    exact w.property.1 _ _ hz
  · intro e z hz
    rw [base_target] at hz
    exact w.property.2.1 _ _ hz
  intro e f z hz hx u v
  obtain ⟨hx',h⟩ := base_overlap e f hx
  rw [base_target] at hz
  have he := w.property.2.2 _ _ _ hz hx' u v
  change w.val (baseChart e) z ![u,v] =
    w.val (baseChart f) ((f.val ∘ e.val.symm) z)
      ![fderiv ℂ (f.val ∘ e.val.symm) z u, fderiv ℂ (f.val ∘ e.val.symm) z v]
  rw [h]
  exact he

variable [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]

/-- The obstruction persists in every dimension admitting a nonempty
compact Kähler manifold. Both summands carry the given metric. -/
theorem ddbar_disjoint_union_counterexample [Nonempty X] {w : ↥(closedForms n X)}
    (hw : IsKahler w) :
    (∃ b : ↥(closedForms n (X ⊕ X)), IsKahler b) ∧
    IsExactForm (0 : ↥(closedForms n (X ⊕ X))) ∧
    ¬ ∃ u : FunR(n, X ⊕ X), ddC n (X ⊕ X) u = 0 ∧
      ∀ v : FunR(n, X ⊕ X), ddC n (X ⊕ X) v = 0 →
        ∃ c : ℝ, ∀ x, v x = u x + c := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨ha,_,hne⟩ := zero_form_counterexample (n := n) (x := (Sum.inl x : X ⊕ X))
    (y := Sum.inr x) isClopen_range_inl ⟨x,rfl⟩ (by simp)
  refine ⟨⟨⟨_,doubled_closed w⟩,?_⟩,ha,hne⟩
  intro e z hz v hv
  rw [base_target] at hz
  exact hw (baseChart e) z hz v hv

end Sum
end KAWA
