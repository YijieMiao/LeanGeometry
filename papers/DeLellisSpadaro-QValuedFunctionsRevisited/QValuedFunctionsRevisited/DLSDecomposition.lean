module

public import QValuedFunctionsRevisited.MatchingTopology
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.Sort

/-! # Measurable selection of Q-valued maps

De Lellis–Spadaro, Proposition 0.4. Order the sheets using a Borel embedding
of the target in the real line. The ordered tuples form a Borel set, and
forgetting the ordering gives a continuous bijection from that set onto
the unordered configurations. Lusin–Souslin yields its measurable inverse.
-/

public section
noncomputable section
namespace BoundaryMinimizers
open Set Function MeasureTheory

attribute [local instance] matchingMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Q : ℕ}
  [MeasurableSpace (Sym E Q)] [BorelSpace (Sym E Q)]

/-- A single Borel rule labels every configuration, including those with repeated sheets. -/
theorem exists_measurable_enumeration :
    ∃ G : Sym E Q → (Fin Q → E), Measurable G ∧
      ∀ s, (List.ofFn (G s) : Multiset E) = s.val := by
  classical
  obtain ⟨rank, hr⟩ := exists_measurableEmbedding_real E
  let S := {a : Fin Q → E | Monotone (rank ∘ a)}
  have hS : MeasurableSet S := by
    have heq : S = ⋂ i : Fin Q, ⋂ j : Fin Q, ⋂ (_ : i ≤ j), {a : Fin Q → E | rank (a i) ≤ rank (a j)} := by
      ext a
      simp [S, Monotone]
    rw [heq]
    exact .iInter (fun i => .iInter (fun j => .iInter (fun _ => measurableSet_le
      (hr.measurable.comp (measurable_pi_apply i)) (hr.measurable.comp (measurable_pi_apply j)))))
  let F (a : Fin Q → E) := forgetLabels (WithLp.toLp 2 a)
  have hval (a : Fin Q → E) : (F a).val = (List.ofFn a : Multiset E) := rfl
  have hc : Continuous F := forgetLabels_lipschitz.continuous.comp (PiLp.continuous_toLp 2 _)
  have hinj : InjOn F S := by
    intro a ha b hb hab
    have hperm : (List.ofFn a).Perm (List.ofFn b) := Multiset.coe_eq_coe.mp
      ((hval a).symm.trans ((congrArg Subtype.val hab).trans (hval b)))
    have hperm' : (List.ofFn (rank ∘ a)).Perm (List.ofFn (rank ∘ b)) := by
      simpa only [Function.comp_def, List.ofFn_comp'] using hperm.map rank
    have heq := List.Perm.eq_of_pairwise' (r := (· ≤ ·))
      (show Monotone (rank ∘ a) from ha).sortedLE_ofFn.pairwise
      (show Monotone (rank ∘ b) from hb).sortedLE_ofFn.pairwise hperm'
    exact funext fun i => hr.injective (congrFun (List.ofFn_inj.mp heq) i)
  have hsup : Surjective (S.domRestrict F) := by
    intro s
    let p := Tuple.sort (rank ∘ sheets s)
    refine ⟨⟨sheets s ∘ p, ?_⟩, Subtype.ext ?_⟩
    · exact Tuple.monotone_sort (rank ∘ sheets s)
    · exact (hval _).trans ((Multiset.coe_eq_coe.mpr (p.ofFn_comp_perm _)).trans (ofFn_sheets _))
  let emb := hc.continuousOn.measurableEmbedding hS hinj
  have : Nonempty S := ⟨⟨fun _ => 0, monotone_const⟩⟩
  refine ⟨fun s => (emb.invFun s).val, measurable_subtype_coe.comp emb.measurable_invFun, fun s => ?_⟩
  obtain ⟨a,rfl⟩ := hsup s
  exact (congrArg (fun x : S => (List.ofFn x.val : Multiset E)) (emb.leftInverse_invFun a)).trans (hval _).symm

/-- De Lellis–Spadaro, Proposition 0.4. The domain can be any measurable space.
For its measurable representative the selection recovers the value at every point. -/
theorem measurable_selection {X : Type*} [MeasurableSpace X]
    (f : X → Sym E Q) (hf : Measurable f) :
    ∃ g : Fin Q → X → E, (∀ i, Measurable (g i)) ∧
      ∀ x, (List.ofFn (fun i => g i x) : Multiset E) = (f x).val := by
  obtain ⟨G,hG,hval⟩ := exists_measurable_enumeration (E := E) (Q := Q)
  exact ⟨fun i x => G (f x) i, fun i => (measurable_pi_apply i).comp (hG.comp hf),
    fun x => hval _⟩

/-- A representative measurable only up to a null set has measurable sheets with
the almost-everywhere reconstruction in equation (0.1). -/
theorem ae_measurable_selection {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → Sym E Q} (hf : AEMeasurable f μ) :
    ∃ g : Fin Q → X → E, (∀ i, Measurable (g i)) ∧
      ∀ᵐ x ∂μ, (List.ofFn (fun i => g i x) : Multiset E) = (f x).val := by
  obtain ⟨g, hg, he⟩ := measurable_selection (hf.mk f) hf.measurable_mk
  exact ⟨g, hg, hf.ae_eq_mk.mono fun x hx => (he x).trans (congrArg Subtype.val hx.symm)⟩

end BoundaryMinimizers
