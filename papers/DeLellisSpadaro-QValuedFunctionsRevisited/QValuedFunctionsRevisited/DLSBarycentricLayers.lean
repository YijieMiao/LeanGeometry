module

public import QValuedFunctionsRevisited.DLSSimplicialRetraction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! # Barycentric coordinates from the levels of a finite vector

The weight of a nonempty set of coordinates is the length of the interval on
which it is the superlevel set. The nonzero weights form a chain of faces.
-/

public section
noncomputable section
namespace BoundaryMinimizers
open Set Metric MeasureTheory
open scoped NNReal Function
variable {V : Type*} [Fintype V]
/-- Vertices of the barycentric subdivision are nonempty faces. -/
abbrev NonemptyFace (V : Type*) := {s : Finset V // s.Nonempty}

private def band (x : V → ℝ) (s : NonemptyFace V) : Set ℝ :=
  {t | 0 < t ∧ ∀ i, i ∈ s.val ↔ t ≤ x i}

private theorem band_measurable (x : V → ℝ) (s : NonemptyFace V) : MeasurableSet (band x s) := by
  classical
  have eq : band x s = Ioi 0 ∩ ⋂ i, (if i ∈ s.val then Iic (x i) else Ioi (x i)) := by
    ext t
    simp [band]
    grind
  rw [eq]
  exact measurableSet_Ioi.inter (.iInter fun i => by split_ifs <;> measurability)

omit [Fintype V] in
private theorem band_finite (x : V → ℝ) (s : NonemptyFace V) : volume (band x s) ≠ ⊤ := by
  obtain ⟨i,hi⟩ := s.prop
  have hs : band x s ⊆ Ioc 0 (x i) := fun t ht => ⟨ht.1, (ht.2 i).mp hi⟩
  apply measure_ne_top_of_subset hs
  simp [Real.volume_Ioc]

/-- Weight of a face in the barycentric coordinates of a nonnegative vector. -/
def barycentricLayers (x : V → ℝ) (s : NonemptyFace V) : ℝ := volume.real (band x s)

omit [Fintype V] in
theorem barycentricLayers_nonneg (x : V → ℝ) (s : NonemptyFace V) : 0 ≤ barycentricLayers x s :=
  measureReal_nonneg

omit [Fintype V] in
/-- Any two positive level faces are nested. -/
theorem barycentricLayers_nested {x : V → ℝ} {s u : NonemptyFace V}
    (hs : 0 < barycentricLayers x s) (hu : 0 < barycentricLayers x u) :
    s.val ⊆ u.val ∨ u.val ⊆ s.val := by
  obtain ⟨t,ht⟩ := nonempty_of_measureReal_ne_zero hs.ne'
  obtain ⟨v,hv⟩ := nonempty_of_measureReal_ne_zero hu.ne'
  rcases le_total t v with h | h
  · exact Or.inr (fun i hi => (ht.2 i).mpr (h.trans ((hv.2 i).mp hi)))
  · exact Or.inl (fun i hi => (hv.2 i).mpr (h.trans ((ht.2 i).mp hi)))

omit [Fintype V] in
/-- Each member of a positive level face is a positive coordinate. -/
theorem pos_of_mem_pos_barycentricLayer {x : V → ℝ} {s : NonemptyFace V}
    (hs : 0 < barycentricLayers x s) {i : V} (hi : i ∈ s.val) : 0 < x i := by
  obtain ⟨t,ht⟩ := nonempty_of_measureReal_ne_zero hs.ne'
  exact ht.1.trans_le ((ht.2 i).mp hi)

/-- Linear synthesis adds the weights of all faces containing a coordinate. -/
@[expose] def synthesizeLayers (w : NonemptyFace V → ℝ) (i : V) : ℝ := by
  classical exact ∑ s, if i ∈ s.val then w s else 0

/-- Integrating each coordinate over its superlevel sets gives the original
nonnegative vector. For unrestricted input one obtains the positive part. -/
theorem synthesize_barycentricLayers (x : V → ℝ) (i : V) :
    synthesizeLayers (barycentricLayers x) i = max (x i) 0 := by
  classical
  let f (s : NonemptyFace V) := if i ∈ s.val then band x s else ∅
  have coll : (⋃ s, f s) = Ioc 0 (x i) := by
    ext t
    constructor
    · rintro ht
      obtain ⟨s,hs⟩ := mem_iUnion.mp ht
      dsimp [f] at hs
      split_ifs at hs with hi
      · exact ⟨hs.1,(hs.2 i).mp hi⟩
      · exact hs.elim
    · rintro ⟨ht,hi⟩
      let S := Finset.univ.filter (fun j => t ≤ x j)
      have hS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
      apply mem_iUnion.mpr
      refine ⟨⟨S,i,hS⟩,?_⟩
      simp [f,hS,band,ht,S]
  have disj : Pairwise (Disjoint on f) := by
    intro s u hsu
    apply disjoint_left.mpr
    intro t hs hu
    dsimp [f] at hs hu
    split_ifs at hs hu <;> try contradiction
    exact hsu (Subtype.ext (Finset.ext fun j => (hs.2 j).trans (hu.2 j).symm))
  have ms (s) : MeasurableSet (f s) := by dsimp [f]; split_ifs <;> simp [band_measurable]
  have fin (s) : volume (f s) ≠ ⊤ := by dsimp [f]; split_ifs <;> simp [band_finite]
  have h := measureReal_iUnion_fintype (μ := volume) disj ms fin
  rw [coll,Real.volume_real_Ioc,sub_zero] at h
  rw [h]
  unfold synthesizeLayers
  apply Finset.sum_congr rfl
  intro s _
  dsimp [f]
  split_ifs <;> simp [barycentricLayers]

/-- Moving a coordinate can change its superlevel memberships only on the
interval between the old and new values. -/
theorem barycentricLayers_lipschitz : LipschitzWith (Fintype.card V)
    (barycentricLayers (V := V)) := by
  classical
  have bound (x y : V → ℝ) (s : NonemptyFace V) :
      barycentricLayers x s ≤ barycentricLayers y s + Fintype.card V * dist x y := by
    let I (i : V) := uIoc (x i) (y i)
    have sub : band x s ⊆ band y s ∪ ⋃ i, I i := by
      intro t ht
      by_cases h : t ∈ ⋃ i, I i
      · exact Or.inr h
      · refine Or.inl ⟨ht.1,fun i => (ht.2 i).trans ?_⟩
        have hn : t ∉ uIoc (x i) (y i) := fun hm => h (mem_iUnion.mpr ⟨i,hm⟩)
        simp only [uIoc,mem_Ioc] at hn
        grind
    have fin : volume (⋃ i, I i) ≠ ⊤ := by
      apply ne_top_of_le_ne_top _ (measure_iUnion_le I)
      simp [tsum_fintype, I, Real.volume_uIoc]
    have vol (i : V) : volume.real (I i) = dist (x i) (y i) := by
      simp [I, Measure.real,Real.volume_uIoc,Real.dist_eq,abs_sub_comm]
    calc
      _ ≤ volume.real (band y s ∪ ⋃ i, I i) := measureReal_mono sub (measure_union_ne_top (band_finite _ _) fin)
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ barycentricLayers y s + ∑ i, volume.real (I i) := add_le_add_right (measureReal_iUnion_fintype_le I) _
      _ ≤ _ := by
        simp_rw [vol]
        gcongr
        calc
          _ ≤ ∑ _ : V, dist x y := Finset.sum_le_sum fun i _ => dist_le_pi_dist x y i
          _ = _ := by simp
  apply LipschitzWith.of_dist_le_mul
  intro x y
  refine (dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)).mpr fun s => ?_
  have h := bound x y s
  have h' := bound y x s
  rw [dist_comm y x] at h'
  rw [Real.dist_eq,abs_le]
  norm_cast
  constructor <;> linarith

/-- Every chain of nonnegative coefficients occurs as the barycentric layers
of its synthesis. -/
theorem barycentricLayers_synthesize (w : NonemptyFace V → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hchain : ∀ s u, 0 < w s → 0 < w u → s.val ⊆ u.val ∨ u.val ⊆ s.val) :
    barycentricLayers (synthesizeLayers w) = w := by
  classical
  let x := synthesizeLayers w
  have hn (i : V) : 0 ≤ x i := Finset.sum_nonneg fun s _ => by split_ifs <;> simp [hw]
  have hle (s : NonemptyFace V) : w s ≤ barycentricLayers x s := by
    by_cases hs : 0 < w s
    · let lower := ∑ u : NonemptyFace V, if s.val ⊂ u.val then w u else 0
      have hlow : 0 ≤ lower := Finset.sum_nonneg fun u _ => by split_ifs <;> simp [hw]
      have hband : Ioc lower (lower + w s) ⊆ band x s := by
        intro t ht
        refine ⟨hlow.trans_lt ht.1,fun i => ?_⟩
        constructor
        · intro hi
          refine ht.2.trans ?_
          have hone : (∑ u : NonemptyFace V, if s = u then w u else 0) = w s := by simp
          change lower + w s ≤ x i
          rw [← hone]
          dsimp only [lower,x,synthesizeLayers]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro u _
          by_cases he : s = u
          · subst u
            simp [hi]
          · by_cases hu : s.val ⊂ u.val
            · simp [he,hu,hu.subset hi]
            · simp [he,hu]; split_ifs <;> simp [hw]
        · contrapose!
          intro hi
          refine lt_of_le_of_lt ?_ ht.1
          apply Finset.sum_le_sum
          intro u _
          by_cases hu : i ∈ u.val
          · simp only [hu, ↓reduceIte]
            by_cases hpos : 0 < w u
            · have hsub : s.val ⊂ u.val := by
                obtain h | h := hchain s u hs hpos
                · exact Finset.ssubset_iff_subset_ne.mpr ⟨h,fun eq => hi (eq ▸ hu)⟩
                · exact (hi (h hu)).elim
              simp [hsub]
            · simp [le_antisymm (le_of_not_gt hpos) (hw u)]
          · simp [hu]; split_ifs <;> simp [hw]
      have hl := measureReal_mono (μ := volume) hband (band_finite _ _)
      rw [Real.volume_real_Ioc_of_le (by linarith)] at hl
      change w s ≤ volume.real (band x s)
      linarith
    · exact (le_of_not_gt hs).trans (barycentricLayers_nonneg _ _)
  funext s
  obtain ⟨i,hi⟩ := s.prop
  have hh (u : NonemptyFace V) (_ : u ∈ Finset.univ) :
      (if i ∈ u.val then w u else 0) ≤ (if i ∈ u.val then barycentricLayers x u else 0) := by
    split_ifs <;> simp [hle]
  have heq := synthesize_barycentricLayers x i
  rw [max_eq_left (hn i)] at heq
  have := (Finset.sum_eq_sum_iff_of_le hh).mp heq.symm s (Finset.mem_univ s)
  simpa [hi] using this.symm

/-- An equivalence of coordinate indices carries nonempty faces bijectively. -/
@[expose, simps] def faceEquiv {W : Type*} (e : V ≃ W) : NonemptyFace V ≃ NonemptyFace W where
  toFun s := ⟨s.val.map e.toEmbedding, s.prop.map⟩
  invFun s := ⟨s.val.map e.symm.toEmbedding, s.prop.map⟩
  left_inv s := by ext; simp
  right_inv s := by ext; simp

omit [Fintype V] in
/-- Permuting the coordinates merely permutes the barycentric faces. -/
theorem barycentricLayers_relabel {W : Type*} (e : V ≃ W) (x : W → ℝ) (s : NonemptyFace V) :
    barycentricLayers (x ∘ e) s = barycentricLayers x (faceEquiv e s) := by
  suffices band (x ∘ e) s = band x (faceEquiv e s) by rw [barycentricLayers,barycentricLayers,this]
  ext t
  change (0<t ∧ ∀ i, i ∈ s.val ↔ t ≤ x (e i)) ↔ (0<t ∧ ∀ j, j ∈ s.val.map e.toEmbedding ↔ t ≤ x j)
  constructor
  · rintro ⟨ht,h⟩
    exact ⟨ht,fun j => by simpa using h (e.symm j)⟩
  · rintro ⟨ht,h⟩
    exact ⟨ht,fun i => by simpa using h (e i)⟩

/-- The linear synthesis of level weights is Lipschitz for the supremum norm. -/
theorem synthesizeLayers_lipschitz : LipschitzWith (Fintype.card (NonemptyFace V))
    (synthesizeLayers (V := V)) := by
  classical
  apply LipschitzWith.of_dist_le_mul
  intro x y
  refine (dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)).mpr fun i => ?_
  rw [Real.dist_eq,synthesizeLayers,synthesizeLayers,← Finset.sum_sub_distrib]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : NonemptyFace V, dist x y := Finset.sum_le_sum fun s _ => by
      split_ifs
      · exact dist_le_pi_dist x y s
      · simp
    _ = _ := by simp

theorem synthesizeLayers_nonneg {w : NonemptyFace V → ℝ} (hw : ∀ s, 0 ≤ w s) (i : V) :
    0 ≤ synthesizeLayers w i := by
  classical
  exact Finset.sum_nonneg fun s _ => by split_ifs <;> simp [hw]

theorem exists_face_of_synthesize_pos {w : NonemptyFace V → ℝ} {i : V}
    (h : 0 < synthesizeLayers w i) : ∃ s, 0 < w s ∧ i ∈ s.val := by
  classical
  by_contra! hh
  refine (not_le.mpr h) (Finset.sum_nonpos fun s _ => ?_)
  split_ifs with hi
  · exact le_of_not_gt (fun hs => hh _ hs hi)
  · rfl

end BoundaryMinimizers
