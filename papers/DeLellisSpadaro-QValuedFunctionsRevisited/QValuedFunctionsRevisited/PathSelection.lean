module

public import QValuedFunctionsRevisited.Matching
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Combinatorics.Compactness
import Mathlib.Data.Finset.Max

/-! # Ordered selections with a common variation bound
The path estimate in De Lellis–Spadaro (1.2) lifts to a simultaneous
labeling with the same bound in the Euclidean product metric. On a finite
ordered set match each successive pair optimally. Rado's selection lemma
makes these local choices compatible on the entire parameter set.
-/

public section
namespace BoundaryMinimizers

variable {ι E : Type*} [LinearOrder ι] [NormedAddCommGroup E] {Q : ℕ}

private theorem finite_path_selection (f : ι → Sym E Q) (V : ι → ℝ)
    (hf : ∀ a b, a ≤ b → matchingDist (f a) (f b) ≤ V b - V a) (s : Finset ι) :
    ∃ p : ι → Equiv.Perm (Fin Q), ∀ a ∈ s, ∀ b ∈ s, a ≤ b →
      pairingCost (sheets (f a) ∘ p a) (sheets (f b) ∘ p b) ≤ V b - V a := by
  classical
  induction s using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 1, by simp⟩
  | insert c s hc ih =>
    obtain ⟨p, hp⟩ := ih
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨p, by simp [pairingCost]⟩
    let m := s.max' hs
    have hm : m ∈ s := s.max'_mem hs
    obtain ⟨q, hq⟩ := matchingDist_attained (f m) (f c)
    have stepCost := hq.trans (pairingCost_eq (sheets (f m)) (sheets (f c) ∘ q)).symm
    let p' := Function.update p c ((p m).trans q)
    have hold {x} (hx : x ∈ s) : p' x = p x := Function.update_of_ne (hc x hx).ne _ _
    refine ⟨p', ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · exact (dist_self _).le.trans_eq (sub_self _).symm
      · have step : pairingCost (sheets (f m) ∘ p m) (sheets (f b) ∘ p' b) =
            matchingDist (f m) (f b) := by
          rw [show p' b = (p m).trans q from Function.update_self .., stepCost]
          exact pairingCost_relabel (sheets (f m)) (sheets (f b) ∘ q) _
        rw [hold ha]
        calc
          _ ≤ pairingCost (sheets (f a) ∘ p a) (sheets (f m) ∘ p m) +
                pairingCost (sheets (f m) ∘ p m) (sheets (f b) ∘ p' b) := dist_triangle _ _ _
          _ ≤ (V m - V a) + (V b - V m) :=
            add_le_add (hp a ha m hm (s.le_max' a ha)) (step.le.trans (hf m b (hc m hm).le))
          _ = _ := sub_add_sub_cancel' ..
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · exact False.elim ((hc b (by assumption)).not_ge hab)
      · rw [hold ha, hold hb]
        exact hp a ha b hb hab

/-- A labeling valid at all times with the same additive bound as the unordered path. -/
theorem exists_controlled_path_selection (f : ι → Sym E Q) (V : ι → ℝ)
    (hf : ∀ a b, a ≤ b → matchingDist (f a) (f b) ≤ V b - V a) :
    ∃ g : ι → Fin Q → E, (∀ a, (List.ofFn (g a) : Multiset E) = (f a).val) ∧
      ∀ a b, a ≤ b → pairingCost (g a) (g b) ≤ V b - V a := by
  classical
  choose p hp using finite_path_selection f V hf
  obtain ⟨χ, hχ⟩ := Finset.rado_selection p
  refine ⟨fun a => sheets (f a) ∘ χ a, fun a => ?_, fun a b hab => ?_⟩
  · exact (Multiset.coe_eq_coe.mpr ((χ a).ofFn_comp_perm _)).trans (ofFn_sheets _)
  · obtain ⟨t, hsub, he⟩ := hχ {a,b}
    have ha : a ∈ ({a,b} : Finset ι) := by simp
    have hb : b ∈ ({a,b} : Finset ι) := by simp
    dsimp only
    rw [he a ha, he b hb]
    exact hp t a (hsub ha) b (hsub hb) hab

/-- The interval estimate (1.2) produces absolutely continuous sheets with the same
product-metric control. The endpoint values are part of the selection. -/
theorem exists_ac_path_selection {a b : ℝ} (f : ℝ → Sym E Q) (V : ℝ → ℝ)
    (hV : AbsolutelyContinuousOnInterval V a b)
    (hf : ∀ x ∈ Set.uIcc a b, ∀ y ∈ Set.uIcc a b, x ≤ y →
      matchingDist (f x) (f y) ≤ V y - V x) :
    ∃ g : ℝ → Fin Q → E, (∀ x, (List.ofFn (g x) : Multiset E) = (f x).val) ∧
      (∀ i, AbsolutelyContinuousOnInterval (fun x => g x i) a b) ∧
      ∀ x ∈ Set.uIcc a b, ∀ y ∈ Set.uIcc a b, x ≤ y →
        pairingCost (g x) (g y) ≤ V y - V x := by
  classical
  obtain ⟨k, hk, hkv⟩ := exists_controlled_path_selection
    (fun x : Set.uIcc a b => f x) (fun x : Set.uIcc a b => V x)
    (fun x y h => hf x x.2 y y.2 h)
  let g (x : ℝ) := if hx : x ∈ Set.uIcc a b then k ⟨x, hx⟩ else sheets (f x)
  have hcost (x) (hx : x ∈ Set.uIcc a b) (y) (hy : y ∈ Set.uIcc a b) (h : x ≤ y) :
      pairingCost (g x) (g y) ≤ V y - V x := by
    simpa only [g, dite_eq_left hx, dite_eq_left hy] using hkv ⟨x,hx⟩ ⟨y,hy⟩ h
  refine ⟨g, fun x => ?_, fun i => ?_, hcost⟩
  · by_cases hx : x ∈ Set.uIcc a b
    · simpa only [g, dite_eq_left hx] using hk ⟨x,hx⟩
    · simpa only [g, dite_eq_right hx] using ofFn_sheets (f x)
  · have forward (x) (hx : x ∈ Set.uIcc a b) (y) (hy : y ∈ Set.uIcc a b) (h : x ≤ y) :
        dist (g x i) (g y i) ≤ dist (V x) (V y) := calc
      _ ≤ pairingCost (g x) (g y) := PiLp.dist_apply_le (WithLp.toLp 2 (g x)) _ i
      _ ≤ V y - V x := hcost x hx y hy h
      _ ≤ _ := by rw [Real.dist_eq, abs_sub_comm]; exact le_abs_self _
    rw [absolutelyContinuousOnInterval_iff] at hV ⊢
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := hV ε hε
    refine ⟨δ, hδ, fun B hB hlen => (Finset.sum_le_sum (fun j hj => ?_)).trans_lt (h B hB hlen)⟩
    obtain ⟨hx,hy⟩ := hB.1 j hj
    rcases le_total (B.2 j).1 (B.2 j).2 with hxy | hyx
    · exact forward _ hx _ hy hxy
    · simpa only [dist_comm] using forward _ hy _ hx hyx

end BoundaryMinimizers
