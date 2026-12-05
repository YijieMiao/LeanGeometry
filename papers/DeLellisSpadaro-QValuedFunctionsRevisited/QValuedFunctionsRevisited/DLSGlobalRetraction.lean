module

public import QValuedFunctionsRevisited.DLSOrbitFlags
public import QValuedFunctionsRevisited.DLSEmbedding
import Mathlib.Tactic.Linarith

/-! # A global Lipschitz retraction for Q-valued configurations

Signed coordinate splitting puts ordered configurations in a finite union of
orthants. Permuting sheets then acts by permuting the axes. This allows the
second barycentric subdivision and its explicit global retraction to descend
to unordered configurations.
-/

public section
noncomputable section
namespace BoundaryMinimizers
open Set Metric
open scoped NNReal
attribute [local instance] matchingMetric
private abbrev Z (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev V (Q n : ℕ) := Fin Q × Fin n × Bool

private def sheetAction (Q n : ℕ) : Equiv.Perm (Fin Q) →* Equiv.Perm (V Q n) where
  toFun p := p.prodCongr (Equiv.refl _)
  map_one' := rfl
  map_mul' _ _ := rfl

private def signed {Q n : ℕ} (a : Fin Q → Z n) (u : V Q n) :=
  if u.2.2 then max ((a u.1) u.2.1) 0 else max (-((a u.1) u.2.1)) 0

private theorem signed_nonneg {Q n : ℕ} (a : Fin Q → Z n) (u) : 0 ≤ signed a u := by
  unfold signed
  split <;> exact le_max_right _ _

private def unsigned {Q n : ℕ} (v : V Q n → ℝ) (i : Fin Q) : Z n :=
  WithLp.toLp 2 (fun j => v (i,j,true) - v (i,j,false))

private theorem unsigned_signed {Q n : ℕ} (a : Fin Q → Z n) : unsigned (signed a) = a := by
  funext i
  apply WithLp.ofLp_injective 2
  funext j
  change max ((a i) j) 0 - max (-((a i) j)) 0 = (a i) j
  grind

private theorem signed_lower {Q n : ℕ} (x : V Q n → ℝ) (hx : x ∈ range signed)
    (y : V Q n → ℝ) (hy : ∀ i, 0 ≤ y i) (hsupp : ∀ i, 0 < y i → 0 < x i) :
    y ∈ range signed := by
  obtain ⟨a,rfl⟩ := hx
  refine ⟨unsigned y,?_⟩
  funext ⟨i,j,b⟩
  have ht := hy (i,j,true)
  have hf := hy (i,j,false)
  have hd : y (i,j,true) = 0 ∨ y (i,j,false) = 0 := by
    by_contra! hn
    have h₁ := hsupp (i,j,true) (lt_of_le_of_ne ht hn.1.symm)
    have h₂ := hsupp (i,j,false) (lt_of_le_of_ne hf hn.2.symm)
    simp [signed] at h₁ h₂
    linarith
  cases b <;> simp [signed,unsigned] <;> grind

private theorem signed_lip {Q n : ℕ} :
    LipschitzWith 1 (fun a : PiLp 2 (fun _ : Fin Q => Z n) => signed a.ofLp) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp only [NNReal.coe_one,one_mul]
  refine (dist_pi_le_iff dist_nonneg).mpr (fun u => ?_)
  have h := (PiLp.dist_apply_le (a u.1) (b u.1) u.2.1).trans (PiLp.dist_apply_le a b u.1)
  have p : LipschitzWith 1 (fun t : ℝ => max t 0) := LipschitzWith.id.max_const 0
  dsimp [signed]
  split
  · exact (by simpa using p.dist_le_mul ((a u.1) u.2.1) ((b u.1) u.2.1) : _ ≤ _).trans h
  · exact (by simpa using p.dist_le_mul (-((a u.1) u.2.1)) (-((b u.1) u.2.1)) : _ ≤ _).trans h

private theorem unsigned_lip (Q n : ℕ) : ∃ C : ℝ≥0,
    LipschitzWith C (fun v : V Q n → ℝ => WithLp.toLp 2 (unsigned v)) := by
  let A := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap
  let B := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin Q => Z n)).symm.toContinuousLinearMap
  let L (i : Fin Q) : (V Q n → ℝ) →L[ℝ] Z n := A.comp (ContinuousLinearMap.pi (fun j : Fin n =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V Q n => ℝ) (i,j,true)) -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V Q n => ℝ) (i,j,false)))
  exact ⟨_,(B.comp (ContinuousLinearMap.pi L)).lipschitzWith⟩

private abbrev coordinates {Q n : ℕ} (s : Sym (Z n) Q) := orbitCoordinates (sheetAction Q n) (signed (sheets s))

private theorem coordinates_range (Q n : ℕ) :
    range (coordinates (Q := Q) (n := n)) =
      simplicialCone (orbitFace (sheetAction Q n) '' range signed) := by
  rw [← orbitCoordinates_image _ _ signed_lower]
  ext v
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨_,⟨sheets s,rfl⟩,rfl⟩
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    let s := forgetLabels (WithLp.toLp 2 a)
    obtain ⟨p,hp⟩ := enumeration_perm ((ofFn_sheets s) : _ = (List.ofFn a : Multiset (Z n)))
    refine ⟨s,?_⟩
    change orbitCoordinates _ (signed (sheets s)) = _
    rw [← hp]
    change orbitCoordinates (sheetAction Q n) (signed a ∘ (sheetAction Q n) p) = orbitCoordinates (sheetAction Q n) (signed a)
    exact orbitCoordinates_relabel (sheetAction Q n) p (signed a)

private theorem coordinates_estimates (Q n : ℕ) :
    ∃ c d : ℝ≥0, LipschitzWith c (coordinates (Q := Q) (n := n)) ∧
      ∀ s t, dist s t ≤ (d : ℝ) * dist (coordinates (n := n) (Q := Q) s) (coordinates t) := by
  let e := sheetAction Q n
  obtain ⟨c,hc⟩ := orbitCoordinates_lipschitz e
  obtain ⟨d,hd⟩ := orbitCoordinates_inverse_bound e
  obtain ⟨k,hk⟩ := unsigned_lip Q n
  refine ⟨c,k*d,LipschitzWith.of_dist_le_mul (fun s t => ?_),fun s t => ?_⟩
  · obtain ⟨p,hp⟩ := matchingDist_attained s t
    have he := orbitCoordinates_relabel e p (signed (sheets t))
    change orbitCoordinates e (signed (sheets t ∘ p)) = coordinates t at he
    change dist (coordinates s) (coordinates t) ≤ _ * matchingDist s t
    rw [← he]
    have hl := signed_lip.dist_le_mul (WithLp.toLp 2 (sheets s)) (WithLp.toLp 2 (sheets t ∘ p))
    simp only [NNReal.coe_one,one_mul] at hl
    have hcost : pairingCost (sheets s) (sheets t ∘ p) = matchingDist s t := (pairingCost_eq ..).trans hp.symm
    exact (hc.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hl.trans_eq hcost) c.2)
  · obtain ⟨p,hp⟩ := hd (signed (sheets s)) (signed (sheets t)) (signed_nonneg _) (signed_nonneg _)
    change dist (signed (sheets s)) (signed (sheets t ∘ p)) ≤ _ at hp
    have hl := hk.dist_le_mul (signed (sheets s)) (signed (sheets t ∘ p))
    simp only [unsigned_signed] at hl
    change pairingCost (sheets s) (sheets t ∘ p) ≤ _ at hl
    rw [NNReal.coe_mul,mul_assoc]
    exact (matchingDist_le s t p).trans (hl.trans (mul_le_mul_of_nonneg_left hp k.2))

universe u

set_option maxHeartbeats 650000 in
/-- A uniform Lipschitz extension theorem into unordered Euclidean
configurations for every metric source. This construction gives a constant
depending on Q and n. -/
theorem matching_lipschitz_extension (Q n : ℕ) :
    ∃ C : ℝ≥0, ∀ (X : Type u) [PseudoMetricSpace X] (B : Set X)
      (f : X → Sym (EuclideanSpace ℝ (Fin n)) Q) (K : ℝ≥0),
      LipschitzOnWith K f B →
      ∃ g : X → Sym (EuclideanSpace ℝ (Fin n)) Q, LipschitzWith (C*K) g ∧ EqOn f g B := by
  classical
  let ξ := coordinates (Q := Q) (n := n)
  obtain ⟨c,d,hc,hd⟩ := coordinates_estimates Q n
  let faces := orbitFace (sheetAction Q n) '' range signed
  have hne : faces.Nonempty := ⟨_,_,⟨fun _ => (0 : Z n),rfl⟩,rfl⟩
  obtain ⟨r,hr,hout,hfix⟩ := simplicialCone_lipschitz_retraction faces hne
  have hir : ∀ z, r z ∈ range ξ := fun z => (coordinates_range Q n).symm ▸ hout z
  choose inv hinv using hir
  have lip : LipschitzWith (d*2) inv := LipschitzWith.of_dist_le_mul (fun z w => by
    have h := hd (inv z) (inv w)
    change dist (inv z) (inv w) ≤ d * dist (ξ (inv z)) (ξ (inv w)) at h
    rw [hinv,hinv] at h
    rw [NNReal.coe_mul,mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (hr.dist_le_mul z w) d.2))
  have left (s) : inv (ξ s) = s := by
    apply dist_le_zero.mp
    have h := hd (inv (ξ s)) s
    change _ ≤ _ * dist (ξ (inv (ξ s))) (ξ s) at h
    rw [hinv, hfix _ ((coordinates_range Q n) ▸ mem_range_self s), dist_self,mul_zero] at h
    exact h
  refine ⟨d*2*c,fun X _ B f K h => ?_⟩
  obtain ⟨g,hg,hfg⟩ := (hc.comp_lipschitzOnWith h).extend_pi
  refine ⟨inv ∘ g,by simpa only [mul_assoc] using lip.comp hg,fun x hx => ?_⟩
  change f x = inv (g x)
  rw [← hfg hx]
  exact (left _).symm

/-- Every bi-Lipschitz realization of the configuration metric has a global
Lipschitz retraction in its containing metric space. -/
theorem matching_retraction_of_bilipschitz {Q n : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {ξ : Sym (EuclideanSpace ℝ (Fin n)) Q → Y} {c d : ℝ≥0} (hξ : LipschitzWith c ξ)
    (hinv : ∀ s t, dist s t ≤ (d : ℝ) * dist (ξ s) (ξ t)) :
    ∃ (K : ℝ≥0) (ρ : Y → Y), LipschitzWith K ρ ∧ (∀ x, ρ x ∈ range ξ) ∧
      ∀ x ∈ range ξ, ρ x = x := by
  classical
  have : Nonempty (Sym (Z n) Q) := ⟨forgetLabels (WithLp.toLp 2 (fun _ => (0 : Z n)))⟩
  have inj : Function.Injective ξ := fun s t h => dist_le_zero.mp (by simpa [h] using hinv s t)
  let f := Function.invFun ξ
  have hleft : Function.LeftInverse f ξ := Function.leftInverse_invFun inj
  have hL : LipschitzOnWith d f (range ξ) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
    rw [hleft,hleft]
    exact hinv _ _
  obtain ⟨C,he⟩ := matching_lipschitz_extension Q n
  obtain ⟨g,hg,hg'⟩ := he Y (range ξ) f d hL
  refine ⟨_,ξ ∘ g,hξ.comp hg,fun _ => mem_range_self _,?_⟩
  rintro _ ⟨s,rfl⟩
  change ξ (g (ξ s)) = ξ s
  rw [← hg' (mem_range_self s),hleft]

/-- All three conclusions of De Lellis–Spadaro Theorem 2.1 in the same
Euclidean space, for all positive target dimensions and multiplicities. -/
theorem almgren_embedding_and_retraction (Q n : ℕ) [NeZero Q] [NeZero n] :
    ∃ (N : ℕ) (C : ℝ) (K : ℝ≥0) (ξ : Sym (EuclideanSpace ℝ (Fin n)) Q →
        EuclideanSpace ℝ (Fin N)) (ρ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      0 < C ∧ Function.Injective ξ ∧ LipschitzWith 1 ξ ∧
      (∀ s t, matchingDist s t ≤ C * dist (ξ s) (ξ t)) ∧
      LipschitzWith K ρ ∧ (∀ x, ρ x ∈ range ξ) ∧ ∀ x ∈ range ξ, ρ x = x := by
  obtain ⟨N,C,hC,ξ,hi,hξ,hd⟩ := almgren_bilipschitz_embedding Q n
  obtain ⟨K,ρ,hρ,hr,hf⟩ := matching_retraction_of_bilipschitz hξ (d := ⟨C,hC.le⟩) hd
  exact ⟨N,C,K,ξ,ρ,hC,hi,hξ,hd,hρ,hr,hf⟩

end BoundaryMinimizers
