module

public import QValuedFunctionsRevisited.DLSBarycentricLayers
import Mathlib.Tactic.Linarith

/-! # Coordinates on finite permutation quotients

After two barycentric subdivisions, each positive vertex is a nested family
of faces. The cardinalities distinguish all members of such a family. A
single group element identifying two maximal common flags therefore
identifies all common marked subflags.
-/

public section
noncomputable section
namespace BoundaryMinimizers
open Set
open scoped NNReal

variable {V G : Type*} [Fintype V] [Group G]
/-- The induced permutation action on nonempty faces. -/
@[expose] def facePermHom (V : Type*) : Equiv.Perm V →* Equiv.Perm (NonemptyFace V) where
  toFun := faceEquiv
  map_one' := by ext s i; simp [Equiv.Perm.one_def]
  map_mul' e d := by ext s i; simp [Equiv.Perm.mul_def, Finset.map_map]

/-- A flag vertex of the second barycentric subdivision. -/
abbrev Flag (V : Type*) := NonemptyFace (NonemptyFace V)

/-- Permutation of flag vertices induced by a permutation of coordinates. -/
@[expose] def flagPermHom (V : Type*) : Equiv.Perm V →* Equiv.Perm (Flag V) :=
  (facePermHom (NonemptyFace V)).comp (facePermHom V)

/-- The orbit relation for an action specified by a permutation representation. -/
@[expose] def coordOrbit {I : Type*} (e : G →* Equiv.Perm I) : Setoid I where
  r a b := ∃ g, e g a = b
  iseqv := ⟨fun a => ⟨1,by simp⟩, by
    rintro a b ⟨g,rfl⟩; exact ⟨g⁻¹,by simp⟩, by
    rintro a b c ⟨g,rfl⟩ ⟨h,rfl⟩; exact ⟨h*g,by simp⟩⟩

/-- The orbit of a second-subdivision vertex. -/
abbrev FlagOrbit (e : G →* Equiv.Perm V) := Quotient (coordOrbit ((flagPermHom V).comp e))

/-- The orbit identifying relabelings of a flag. -/
@[expose] def flagClass (e : G →* Equiv.Perm V) : Flag V → FlagOrbit e :=
  Quotient.mk _

omit [Fintype V] in
private theorem flagClass_eq_iff {e : G →* Equiv.Perm V} {s t : Flag V} :
    flagClass e s = flagClass e t ↔ ∃ g, flagPermHom V (e g) s = t :=
  Quotient.eq

omit [Fintype V] in
private theorem flag_card {e : G →* Equiv.Perm V} {s t : Flag V}
    (h : flagClass e s = flagClass e t) : s.val.card = t.val.card := by
  obtain ⟨g,rfl⟩ := flagClass_eq_iff.mp h
  simp [flagPermHom,facePermHom]

/-- Double subdivision of a vector by its superlevel faces. -/
@[expose] def doubleLayers (x : V → ℝ) := barycentricLayers (barycentricLayers x)

private theorem nested_le {W : Type*} {a b : Finset W}
    (h : a ⊆ b ∨ b ⊆ a) (hn : a.card ≤ b.card) : a ⊆ b := by
  rcases h with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h hn).symm.subset

omit [Fintype V] in
private theorem flag_unique_size {x : V → ℝ} {s t : Flag V}
    (hs : 0 < doubleLayers x s) (ht : 0 < doubleLayers x t) (h : s.val.card = t.val.card) : s = t :=
  Subtype.ext <| Finset.eq_of_subset_of_card_le
    (nested_le (barycentricLayers_nested hs ht) h.le) h.ge

omit [Fintype V] in
private theorem subface_unique_size {x : V → ℝ} {M : Flag V} (hM : 0 < doubleLayers x M)
    {s t : NonemptyFace V} (hs : s ∈ M.val) (ht : t ∈ M.val) (h : s.val.card = t.val.card) : s = t :=
  Subtype.ext <| Finset.eq_of_subset_of_card_le
    (nested_le (barycentricLayers_nested (pos_of_mem_pos_barycentricLayer hM hs)
      (pos_of_mem_pos_barycentricLayer hM ht)) h.le) h.ge

/-- One relabeling aligns all common positive flag coordinates of two points. -/
theorem exists_align_flags (e : G →* Equiv.Perm V) (x y : V → ℝ) :
    ∃ g : G, ∀ s t, 0 < doubleLayers x s → 0 < doubleLayers y t →
      flagClass e s = flagClass e t → flagPermHom V (e g) s = t := by
  classical
  let P : Finset (Flag V × Flag V) := Finset.univ.filter (fun p =>
    0 < doubleLayers x p.1 ∧ 0 < doubleLayers y p.2 ∧ flagClass e p.1 = flagClass e p.2)
  by_cases hn : P.Nonempty
  · obtain ⟨⟨A,B⟩,hAB,hmax⟩ := P.exists_max_image (fun p => p.1.val.card) hn
    obtain ⟨hA,hB,hcol⟩ := (Finset.mem_filter.mp hAB).2
    obtain ⟨g,hg⟩ := flagClass_eq_iff.mp hcol
    refine ⟨g,fun s t hs ht hst => ?_⟩
    have hstP : (s,t) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,ht,hst⟩
    have hn₁ : s.val.card ≤ A.val.card := hmax (s,t) hstP
    have hn₂ : t.val.card ≤ B.val.card := (flag_card hst) ▸ (flag_card hcol) ▸ hn₁
    have ha := nested_le (barycentricLayers_nested hs hA) hn₁
    have hb := nested_le (barycentricLayers_nested ht hB) hn₂
    obtain ⟨h,hh⟩ := flagClass_eq_iff.mp hst
    apply Subtype.ext
    change s.val.map (faceEquiv (e g)).toEmbedding = t.val
    apply Finset.eq_of_subset_of_card_le _ (by simp [← flag_card hst])
    intro v hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
    have hmem (k : G) {a b : Flag V} (eq : flagPermHom V (e k) a = b) {u : NonemptyFace V}
        (hu : u ∈ a.val) : faceEquiv (e k) u ∈ b.val := by
      rw [← eq]
      exact Finset.mem_map.mpr ⟨u,hu,rfl⟩
    have hgu := hmem g hg (ha hu)
    have hhu := hmem h hh hu
    have he : faceEquiv (e g) u = faceEquiv (e h) u :=
      subface_unique_size hB hgu (hb hhu) (by simp)
    exact he ▸ hhu
  · refine ⟨1,fun s t hs ht hst => ?_⟩
    exact (hn ⟨(s,t),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,ht,hst⟩⟩).elim

/-- There are finitely many orbits of flag vertices. -/
noncomputable instance (e : G →* Equiv.Perm V) : Fintype (FlagOrbit e) := Fintype.ofFinite _

/-- Add the coordinates whose flags are equivalent under the action. -/
@[expose] def foldFlagWeights (e : G →* Equiv.Perm V) (w : Flag V → ℝ) (k : FlagOrbit e) : ℝ := by
  classical exact ∑ s, if flagClass e s = k then w s else 0

/-- The coordinates of a configuration in the quotient of the double subdivision. -/
@[expose] def orbitCoordinates (e : G →* Equiv.Perm V) (x : V → ℝ) := foldFlagWeights e (doubleLayers x)

private theorem fold_nonneg (e : G →* Equiv.Perm V) (w : Flag V → ℝ) (hw : ∀ s, 0 ≤ w s)
    (k : FlagOrbit e) : 0 ≤ foldFlagWeights e w k := by
  classical
  exact Finset.sum_nonneg fun s _ => by split_ifs <;> simp [hw]

private theorem fold_at {e : G →* Equiv.Perm V} {w : Flag V → ℝ} {s : Flag V}
    (hw : ∀ t, flagClass e t = flagClass e s → t ≠ s → w t = 0) :
    foldFlagWeights e w (flagClass e s) = w s := by
  classical
  unfold foldFlagWeights
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ h
    split_ifs with eq
    · exact hw t eq h
    · rfl
  · simp

private theorem coord_at {e : G →* Equiv.Perm V} {x : V → ℝ} {s : Flag V}
    (hs : 0 < doubleLayers x s) : orbitCoordinates e x (flagClass e s) = doubleLayers x s := by
  apply fold_at
  intro t h ht
  by_contra hn
  exact ht (flag_unique_size (lt_of_le_of_ne (barycentricLayers_nonneg ..) (Ne.symm hn)) hs (flag_card h))

private theorem coord_pos_iff {e : G →* Equiv.Perm V} {x : V → ℝ} {k : FlagOrbit e} :
    0 < orbitCoordinates e x k ↔ ∃ s, 0 < doubleLayers x s ∧ flagClass e s = k := by
  classical
  constructor
  · contrapose!
    intro h
    apply Finset.sum_nonpos
    intro s _
    split_ifs with hs
    · by_contra! hp
      exact h s hp hs
    · rfl
  · rintro ⟨s,hs,rfl⟩
    rwa [coord_at hs]

/-- Orbit coordinates are invariant under relabeling of the configuration. -/
theorem orbitCoordinates_relabel (e : G →* Equiv.Perm V) (g : G) (x : V → ℝ) :
    orbitCoordinates e (x ∘ e g) = orbitCoordinates e x := by
  classical
  have first : barycentricLayers (x ∘ e g) = barycentricLayers x ∘ faceEquiv (e g) :=
    funext (barycentricLayers_relabel (e g) x)
  have sec (s : Flag V) : doubleLayers (x ∘ e g) s = doubleLayers x (flagPermHom V (e g) s) := by
    rw [doubleLayers,first]
    exact barycentricLayers_relabel _ _ _
  funext k
  unfold orbitCoordinates foldFlagWeights
  simp_rw [sec]
  convert (Equiv.sum_comp (flagPermHom V (e g))
    (fun u => if flagClass e u = k then doubleLayers x u else 0)) using 1
  apply Finset.sum_congr rfl
  intro s _
  have hc : flagClass e s = flagClass e (flagPermHom V (e g) s) := flagClass_eq_iff.mpr ⟨g,rfl⟩
  rw [hc]

/-- With an appropriate single relabeling, every unfolded weight difference
is at most the sup distance of the quotient coordinates. -/
theorem exists_align_doubleLayers (e : G →* Equiv.Perm V) (x y : V → ℝ) :
    ∃ g : G, dist (doubleLayers x) (doubleLayers y ∘ flagPermHom V (e g)) ≤
      dist (orbitCoordinates e x) (orbitCoordinates e y) := by
  classical
  obtain ⟨g,hg⟩ := exists_align_flags e x y
  refine ⟨g,(dist_pi_le_iff dist_nonneg).mpr (fun s => ?_)⟩
  let t := flagPermHom V (e g) s
  let k := flagClass e s
  have ht : flagClass e s = flagClass e t := flagClass_eq_iff.mpr ⟨g,rfl⟩
  have h := dist_le_pi_dist (orbitCoordinates e x) (orbitCoordinates e y) k
  change dist (doubleLayers x s) (doubleLayers y t) ≤ _
  by_cases hs : 0 < doubleLayers x s
  · have ex : orbitCoordinates e x k = doubleLayers x s := coord_at hs
    have ey : orbitCoordinates e y k = doubleLayers y t := by
      by_cases hpos : 0 < orbitCoordinates e y k
      · obtain ⟨u,hu,he⟩ := coord_pos_iff.mp hpos
        have eq : t = u := hg s u hs hu he.symm
        rw [eq,← he,coord_at hu]
      · have hz := le_antisymm (le_of_not_gt hpos) (fold_nonneg e _ (barycentricLayers_nonneg _) k)
        have hzt : ¬ 0 < doubleLayers y t := fun hh => hpos (coord_pos_iff.mpr ⟨t,hh,ht.symm⟩)
        exact hz.trans (le_antisymm (le_of_not_gt hzt) (barycentricLayers_nonneg ..)).symm
    simpa only [ex,ey] using h
  · have hz := le_antisymm (le_of_not_gt hs) (barycentricLayers_nonneg ..)
    by_cases hyt : 0 < doubleLayers y t
    · have hzero : ¬0 < orbitCoordinates e x k := by
        rintro hpos
        obtain ⟨u,hu,he⟩ := coord_pos_iff.mp hpos
        have eq := (flagPermHom V (e g)).injective (hg u t hu hyt (he.trans ht))
        exact hs (eq ▸ hu)
      have ex := le_antisymm (le_of_not_gt hzero) (fold_nonneg e _ (barycentricLayers_nonneg _) k)
      have ey : orbitCoordinates e y k = doubleLayers y t := (congrArg (orbitCoordinates e y) ht).trans (coord_at hyt)
      simpa only [ex,ey,hz] using h
    · rw [hz,le_antisymm (le_of_not_gt hyt) (barycentricLayers_nonneg ..),dist_self]
      exact dist_nonneg

/-- All represented flags of a point, recorded without multiplicity. -/
noncomputable def orbitFace (e : G →* Equiv.Perm V) (x : V → ℝ) : Finset (FlagOrbit e) := by
  classical exact Finset.univ.filter (fun k => 0 < orbitCoordinates e x k)

/-- On any union of coordinate orthants, the quotient coordinates have image
a union of coordinate orthants as well. -/
theorem orbitCoordinates_image (e : G →* Equiv.Perm V) (K : Set (V → ℝ))
    (hK : ∀ x ∈ K, ∀ y : V → ℝ, (∀ i, 0 ≤ y i) → (∀ i, 0 < y i → 0 < x i) → y ∈ K) :
    orbitCoordinates e '' K = simplicialCone (orbitFace e '' K) := by
  classical
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨orbitFace e x,⟨x,hx,rfl⟩,fold_nonneg e _ (barycentricLayers_nonneg _),fun k hk => ?_⟩
    have hn : ¬0 < orbitCoordinates e x k := by simpa [orbitFace] using hk
    exact le_antisymm (le_of_not_gt hn) (fold_nonneg e _ (barycentricLayers_nonneg _) _)
  · rintro ⟨_,⟨x,hx,rfl⟩,hv,hzero⟩
    let z (s : Flag V) := if 0 < doubleLayers x s then v (flagClass e s) else 0
    let w := synthesizeLayers z
    let y := synthesizeLayers w
    have hz (s) : 0 ≤ z s := by dsimp [z]; split_ifs <;> simp [hv]
    have hw (s) : 0 ≤ w s := synthesizeLayers_nonneg hz s
    have hzpos (s) (h : 0 < z s) : 0 < doubleLayers x s := by
      by_contra hh
      simp [z,hh] at h
    have hwpos (s) (hs : 0 < w s) : 0 < barycentricLayers x s := by
      obtain ⟨t,ht,hst⟩ := exists_face_of_synthesize_pos hs
      exact pos_of_mem_pos_barycentricLayer (hzpos t ht) hst
    have hy : y ∈ K := hK x hx y (synthesizeLayers_nonneg hw) (by
      intro i hi
      obtain ⟨s,hs,his⟩ := exists_face_of_synthesize_pos hi
      exact pos_of_mem_pos_barycentricLayer (hwpos s hs) his)
    have hyw : barycentricLayers y = w := barycentricLayers_synthesize w hw
      (fun s t hs ht => barycentricLayers_nested (hwpos s hs) (hwpos t ht))
    have hwz : barycentricLayers w = z := barycentricLayers_synthesize z hz
      (fun s t hs ht => barycentricLayers_nested (hzpos s hs) (hzpos t ht))
    refine ⟨y,hy,?_⟩
    change foldFlagWeights e (barycentricLayers (barycentricLayers y)) = v
    rw [hyw,hwz]
    funext k
    by_cases hk : k ∈ orbitFace e x
    · have hc : 0 < orbitCoordinates e x k := by simpa [orbitFace] using hk
      obtain ⟨s,hs,rfl⟩ := coord_pos_iff.mp hc
      have hval : foldFlagWeights e z (flagClass e s) = z s := fold_at (fun t h ht => by
        have hn : ¬0 < doubleLayers x t := fun hh => ht (flag_unique_size hh hs (flag_card h))
        simp [z,hn])
      simpa [z,hs] using hval
    · rw [hzero k hk]
      unfold foldFlagWeights
      apply Finset.sum_eq_zero
      intro s _
      by_cases hs : flagClass e s = k
      · have hn : ¬0 < doubleLayers x s := fun hp => hk (by
          simpa [orbitFace] using (coord_pos_iff.mpr ⟨s,hp,hs⟩ : 0 < orbitCoordinates e x k))
        simp [hs,z,hn]
      · simp [hs]

/-- The compression to the flag orbits is globally Lipschitz. -/
theorem orbitCoordinates_lipschitz (e : G →* Equiv.Perm V) :
    ∃ C : ℝ≥0, LipschitzWith C (orbitCoordinates e) := by
  classical
  have hf : LipschitzWith (Fintype.card (Flag V)) (foldFlagWeights e) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    refine (dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)).mpr fun k => ?_
    rw [Real.dist_eq,foldFlagWeights,foldFlagWeights,← Finset.sum_sub_distrib]
    calc
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Flag V, dist x y := Finset.sum_le_sum fun s _ => by
        split_ifs
        · exact dist_le_pi_dist x y s
        · simp
      _ = _ := by simp
  exact ⟨_,hf.comp (barycentricLayers_lipschitz.comp barycentricLayers_lipschitz)⟩

/-- The inverse metric estimate, up to permutation of the original coordinates. -/
theorem orbitCoordinates_inverse_bound (e : G →* Equiv.Perm V) :
    ∃ C : ℝ≥0, ∀ x y : V → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      ∃ g : G, dist x (y ∘ e g) ≤ (C : ℝ) * dist (orbitCoordinates e x) (orbitCoordinates e y) := by
  let S := synthesizeLayers (V := V) ∘ synthesizeLayers
  have lip := (synthesizeLayers_lipschitz (V := V)).comp (synthesizeLayers_lipschitz (V := NonemptyFace V))
  have recover (u : V → ℝ) (hu : ∀ i, 0 ≤ u i) : S (doubleLayers u) = u := by
    have he : synthesizeLayers (doubleLayers u) = barycentricLayers u :=
      funext fun i => (synthesize_barycentricLayers _ i).trans (max_eq_left (barycentricLayers_nonneg ..))
    change synthesizeLayers (synthesizeLayers (doubleLayers u)) = u
    rw [he]
    exact funext fun i => (synthesize_barycentricLayers _ _).trans (max_eq_left (hu i))
  refine ⟨(Fintype.card (NonemptyFace V) : ℝ≥0) * (Fintype.card (Flag V) : ℝ≥0),fun x y hx hy => ?_⟩
  obtain ⟨g,hg⟩ := exists_align_doubleLayers e x y
  refine ⟨g,?_⟩
  have hchange : doubleLayers (y ∘ e g) = doubleLayers y ∘ flagPermHom V (e g) := by
    have h₁ : barycentricLayers (y ∘ e g) = barycentricLayers y ∘ faceEquiv (e g) :=
      funext (barycentricLayers_relabel (e g) y)
    unfold doubleLayers
    rw [h₁]
    exact funext (barycentricLayers_relabel _ _)
  have h := lip.dist_le_mul (doubleLayers x) (doubleLayers (y ∘ e g))
  change dist (S _) (S _) ≤ _ at h
  rw [recover x hx, recover (y ∘ e g) (fun i => hy _),hchange] at h
  exact h.trans (mul_le_mul_of_nonneg_left hg (by positivity))

end BoundaryMinimizers
