module

public import QValuedFunctionsRevisited.MatchingTopology
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # Lipschitz decomposition of separated unordered maps

De Lellis–Spadaro, Proposition 1.6. An optimal matching to one reference value
transports a separated partition to every point. No optimal matching between
two other values can cross the transported partition.
-/

public section
noncomputable section
namespace BoundaryMinimizers
open Set Function
variable {Q : ℕ} {E X : Type*} [NormedAddCommGroup E]

private theorem separated_partition (a : Fin Q → E) {d : ℝ} (hd : 0 ≤ d)
    {u v : Fin Q} (hfar : ((Q : ℝ) - 1)*d < dist (a u) (a v)) :
    ∃ s : Finset (Fin Q), s.Nonempty ∧ sᶜ.Nonempty ∧
      ∀ i ∈ s, ∀ j ∉ s, d < dist (a i) (a j) := by
  classical
  let good (s : Finset (Fin Q)) := u ∈ s ∧ ∀ i ∈ s, ∀ j ∈ s,
    dist (a i) (a j) ≤ ((s.card : ℝ)-1)*d
  have hsing : good {u} := by simp [good]
  let all := Finset.univ.filter good
  have hne : all.Nonempty := ⟨{u}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsing⟩⟩
  obtain ⟨s, hs, hmax⟩ := all.exists_max_image Finset.card hne
  have hgood : good s := (Finset.mem_filter.mp hs).2
  have hv : v ∉ s := by
    intro h
    have hc : (s.card : ℝ) ≤ Q := by exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin Q))
    exact (not_lt_of_ge ((hgood.2 u hgood.1 v h).trans (mul_le_mul_of_nonneg_right (by linarith) hd))) hfar
  refine ⟨s, ⟨u,hgood.1⟩, ⟨v,Finset.mem_compl.mpr hv⟩, ?_⟩
  intro i hi j hj
  by_contra! hclose
  have hcard : ((insert j s).card : ℝ) = s.card + 1 := by simp [Finset.card_insert_of_notMem hj]
  have hpoint (k : Fin Q) (hk : k ∈ s) : dist (a k) (a j) ≤ (s.card : ℝ)*d := by
    calc
      _ ≤ dist (a k) (a i) + dist (a i) (a j) := dist_triangle _ _ _
      _ ≤ ((s.card : ℝ)-1)*d + d := add_le_add (hgood.2 _ hk _ hi) hclose
      _ = _ := by ring
  have hg' : good (insert j s) := by
    refine ⟨Finset.mem_insert_of_mem hgood.1, ?_⟩
    intro x hx y hy
    rw [hcard, add_sub_cancel_right]
    rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hy with rfl | hy
    · simpa using mul_nonneg (Nat.cast_nonneg s.card) hd
    · rw [dist_comm]; exact hpoint y hy
    · exact hpoint x (by assumption)
    · exact (hgood.2 _ hx _ hy).trans (mul_le_mul_of_nonneg_right (by linarith) hd)
  have := hmax (insert j s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg'⟩)
  simp [Finset.card_insert_of_notMem hj] at this

private def part (s : Finset (Fin Q)) (a : Fin Q → E) : Sym E s.card :=
  ⟨s.val.map a, by simp⟩

omit [NormedAddCommGroup E] in
private theorem enumerate_part {s : Finset (Fin Q)} (e : Fin s.card ≃ s) (a : Fin Q → E) :
    (List.ofFn (fun i => a (e i)) : Multiset E) = (part s a).val := by
  classical
  rw [← Fin.univ_val_map]
  have hmap : Finset.univ.val.map e = Finset.univ.val := by
    exact (Finset.map_val e.toEmbedding Finset.univ).symm.trans (congrArg Finset.val (Finset.map_univ_equiv e))
  calc
    _ = (Finset.univ.val.map e).map (fun x : s => a x) := (Multiset.map_map ..).symm
    _ = _ := by
      rw [hmap]
      simpa [part, Subtype.restrict_def] using (Finset.univ_val_map_subtype_restrict a (· ∈ s))

private theorem part_cost_le {s : Finset (Fin Q)} (a b : Fin Q → E) (p : Equiv.Perm (Fin Q))
    (hp : ∀ i, p i ∈ s ↔ i ∈ s) :
    matchingDist (part s a) (part s b) ≤ pairingCost a (b ∘ p) := by
  classical
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let q := p.subtypePerm hp
  refine (matchingDist_le_pairingCost _ _ (enumerate_part e a) (enumerate_part (e.trans q) b)).trans ?_
  rw [pairingCost_eq, pairingCost_eq]
  apply Real.sqrt_le_sqrt
  let c (i : Fin Q) := dist (a i) (b (p i)) ^ 2
  change (∑ i, c (e i)) ≤ ∑ i, c i
  rw [Equiv.sum_comp e (fun i : s => c i)]
  rw [Finset.sum_coe_sort]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

private theorem cost_coordinate_le (a b : Fin Q → E) (i : Fin Q) :
    dist (a i) (b i) ≤ pairingCost a b :=
  PiLp.dist_apply_le (WithLp.toLp 2 a) (WithLp.toLp 2 b) i

private theorem optimal_cost (s t : Sym E Q) :
    ∃ p : Equiv.Perm (Fin Q), pairingCost (sheets s) (sheets t ∘ p) = matchingDist s t := by
  obtain ⟨p,h⟩ := matchingDist_attained s t
  exact ⟨p,(pairingCost_eq _ _).trans h.symm⟩

/-- DLS Proposition 1.6 in terms of an upper bound R on the oscillation in the
matching metric. The two output maps have no common sheet at any point and
each pairwise distance is bounded by the corresponding input distance. -/
theorem lipschitz_decomposition_of_oscillation (f : X → Sym E Q) (x₀ : X) {R : ℝ}
    (hR : 0 ≤ R) (hf : ∀ x y, matchingDist (f x) (f y) ≤ R)
    {i j : Fin Q} (hfar : 3 * ((Q : ℝ)-1) * R < dist (sheets (f x₀) i) (sheets (f x₀) j)) :
    ∃ K L : ℕ, 0 < K ∧ 0 < L ∧ K + L = Q ∧
      ∃ g : X → Sym E K, ∃ h : X → Sym E L,
      (∀ x, (g x).val + (h x).val = (f x).val) ∧
      (∀ x v, v ∈ (g x).val → v ∉ (h x).val) ∧
      ∀ x y, matchingDist (g x) (g y) ≤ matchingDist (f x) (f y) ∧
        matchingDist (h x) (h y) ≤ matchingDist (f x) (f y) := by
  classical
  let a := sheets (f x₀)
  obtain ⟨s, hs, hcs, hsep⟩ := separated_partition a (d := 3*R) (by positivity)
    (u := i) (v := j) (by dsimp [a]; linarith)
  choose p hp using fun x => optimal_cost (f x₀) (f x)
  let b (x : X) := sheets (f x) ∘ p x
  have href (x : X) (k : Fin Q) : dist (a k) (b x k) ≤ R :=
    (cost_coordinate_le a (b x) k).trans ((hp x).le.trans (hf _ _))
  have near (x y : X) (k l : Fin Q) (hkl : dist (b x k) (b y l) ≤ R) :
      dist (a k) (a l) ≤ 3*R := by
    have h := dist_triangle4 (a k) (b x k) (b y l) (a l)
    have h₁ := href x k
    have h₂ := href y l
    rw [dist_comm] at h₂
    linarith
  refine ⟨s.card, sᶜ.card, Finset.card_pos.mpr hs, Finset.card_pos.mpr hcs, ?_,
    fun x => part s (b x), fun x => part sᶜ (b x), ?_, ?_, ?_⟩
  · simp
  · intro x
    change s.val.map (b x) + sᶜ.val.map (b x) = _
    rw [← Multiset.map_add]
    have huniv : s.val + sᶜ.val = Finset.univ.val := by
      change (s.disjUnion sᶜ (Finset.disjoint_left.mpr (fun _ hi hc => (Finset.mem_compl.mp hc) hi))).val = _
      rw [Finset.disjUnion_eq_union, Finset.union_compl]
    rw [huniv, Fin.univ_val_map]
    exact (Multiset.coe_eq_coe.mpr ((p x).ofFn_comp_perm _)).trans (ofFn_sheets _)
  · intro x v
    change v ∈ s.val.map (b x) → v ∉ sᶜ.val.map (b x)
    intro hv hw
    obtain ⟨k,hk,hkv⟩ := Multiset.mem_map.mp hv
    obtain ⟨l,hl,hlv⟩ := Multiset.mem_map.mp hw
    exact (hsep _ hk _ (Finset.mem_compl.mp hl)).not_ge (near x x k l (by simpa [hkv,hlv] using hR))
  · intro x y
    obtain ⟨π, hπ⟩ := optimal_cost (f x) (f y)
    let q := (p x).trans (π.trans (p y).symm)
    have hq : pairingCost (b x) (b y ∘ q) = matchingDist (f x) (f y) := by
      rw [← hπ, ← pairingCost_relabel (sheets (f x)) (sheets (f y) ∘ π) (p x)]
      congr 1
      funext k
      simp [b, q]
    have hmem (k : Fin Q) : q k ∈ s ↔ k ∈ s := by
      have h1 : dist (b x k) (b y (q k)) ≤ R :=
        (cost_coordinate_le (b x) (b y ∘ q) k).trans (hq.le.trans (hf x y))
      have h2 := near x y k (q k) h1
      constructor
      · intro hk
        by_contra hn
        exact (hsep _ hk _ hn).not_ge ((dist_comm _ _).trans_le h2)
      · intro hk
        by_contra hn
        exact (hsep _ hk _ hn).not_ge h2
    exact ⟨(part_cost_le _ _ q hmem).trans_eq hq,
      (part_cost_le _ _ q (fun k => by simpa using not_congr (hmem k))).trans_eq hq⟩

attribute [local instance] matchingMetric

/-- DLS Proposition 1.6. The domain X may be any metric subspace. Using the extended
diameter also covers a constant map on an unbounded domain. -/
theorem lipschitz_decomposition [PseudoMetricSpace X] {κ : NNReal}
    {f : X → Sym E Q} (hf : LipschitzWith κ f) (x₀ : X) {i j : Fin Q}
    (hfar : ENNReal.ofReal (3 * ((Q : ℝ)-1)) * ((κ : ENNReal) * Metric.ediam (univ : Set X)) <
      edist (sheets (f x₀) i) (sheets (f x₀) j)) :
    ∃ K L : ℕ, 0 < K ∧ 0 < L ∧ K + L = Q ∧
      ∃ g : X → Sym E K, ∃ h : X → Sym E L,
      LipschitzWith κ g ∧ LipschitzWith κ h ∧
      (∀ x, (g x).val + (h x).val = (f x).val) ∧
      (∀ x v, v ∈ (g x).val → v ∉ (h x).val) := by
  let D := (κ : ENNReal) * Metric.ediam (univ : Set X)
  have hij : i ≠ j := by
    rintro rfl
    simp at hfar
  have hQ : 1 < Q := by
    by_contra! hn
    exact hij (Fin.ext (by have := i.isLt; have := j.isLt; omega))
  have hc : 0 < 3 * ((Q : ℝ)-1) := by
    have hh : (1 : ℝ) < Q := by exact_mod_cast hQ
    linarith
  have hD : D ≠ ⊤ := by
    change ENNReal.ofReal _ * D < _ at hfar
    intro hd
    rw [hd, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hfar
    exact (not_lt_of_ge le_top) hfar
  have hbound (x y : X) : matchingDist (f x) (f y) ≤ D.toReal := by
    change dist (f x) (f y) ≤ _
    rw [dist_edist]
    apply ENNReal.toReal_mono hD
    apply (hf x y).trans
    change _ ≤ (κ : ENNReal) * Metric.ediam (univ : Set X)
    gcongr
    exact Metric.edist_le_ediam_of_mem (Set.mem_univ x) (Set.mem_univ y)
  have hfar' := (ENNReal.toReal_lt_toReal (ne_top_of_lt (hfar.trans_le le_top)) (edist_ne_top _ _)).mpr hfar
  change (ENNReal.ofReal _ * D).toReal < _ at hfar'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ← dist_edist] at hfar'
  obtain ⟨K,L,hK,hL,hcard,g,h,hval,hdis,hcost⟩ :=
    lipschitz_decomposition_of_oscillation f x₀ ENNReal.toReal_nonneg hbound hfar'
  exact ⟨K, L, hK, hL, hcard, g, h,
    LipschitzWith.of_dist_le_mul (fun x y => (hcost x y).1.trans (hf.dist_le_mul x y)),
    LipschitzWith.of_dist_le_mul (fun x y => (hcost x y).2.trans (hf.dist_le_mul x y)), hval, hdis⟩

end BoundaryMinimizers
