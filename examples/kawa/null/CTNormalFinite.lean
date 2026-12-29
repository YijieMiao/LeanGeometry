module

public import CTNormalCoordinates

/-!
# A common normal coefficient on finitely many charts

Collins–Tosatti (3.2), pp. 14–15. The `K j` are the compact portions of
the submanifold that the respective charts must keep. Shrinking about
these sets preserves any cover they already provide. The matrix premise
is on the lower right block. The conclusion concerns all ambient entries.
-/

public section
noncomputable section
namespace KAWA.CT
open Matrix Set Filter
open scoped ContDiff Topology MatrixOrder ComplexOrder

variable {p k : ℕ} {ρ : Type*} [Finite ρ]
local notation "V" => (Fin (p + k) → ℂ)
local notation "W" => (Fin k → ℂ)
local notation "M" => Matrix (Fin (p + k)) (Fin (p + k)) ℂ
local notation "J" => tangentIncl p k
local notation "P" => tangentCoords p k
local notation "N" => normalCoords p k

/-- Choose the two smaller open sets in the last sentence of (3.2). -/
theorem exists_nested_chart_sets {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {K B : Set X} (hK : IsCompact K) (hB : IsOpen B) (hKB : K ⊆ B) :
    ∃ R U : Set X, IsOpen R ∧ IsOpen U ∧ K ⊆ R ∧ IsCompact (closure R) ∧
      closure R ⊆ U ∧ IsCompact (closure U) ∧ closure U ⊆ B := by
  obtain ⟨T, hT, hKT, hTB⟩ := exists_compact_between hK hB hKB
  obtain ⟨S, hS, hKS, hST⟩ := exists_compact_between hK isOpen_interior hKT
  have hs := closure_minimal interior_subset hS.isClosed
  have ht := closure_minimal interior_subset hT.isClosed
  exact ⟨interior S, interior T, isOpen_interior, isOpen_interior, hKS,
    hS.of_isClosed_subset isClosed_closure hs, hs.trans hST,
    hT.of_isClosed_subset isClosed_closure ht, ht.trans hTB⟩

/-- One `A` for every member of a finite family. The possible singular
points of the tangential potential can lie in the compact sets. -/
theorem exists_finite_normal_extension {K D : ρ → Set V} {S : ρ → Set W}
    (hK : ∀ j, IsCompact (K j)) (hD : ∀ j, IsOpen (D j)) (hKD : ∀ j, K j ⊆ D j)
    (hKN : ∀ j, ∀ x ∈ K j, ∀ i : Fin p, x (Fin.castAdd k i) = 0)
    {ε : ℝ} (hε : 0 < ε) {α Ω : ρ → V → M}
    (hα : ∀ j, ∀ x ∈ D j, ContinuousAt (α j) x ∧ (α j x).IsHermitian)
    (hΩ : ∀ j, ∀ x ∈ D j, ContinuousAt (Ω j) x ∧ (Ω j x).PosDef)
    {g : ρ → V → ℝ} (hg : ∀ j, ∀ x ∈ D j, ContDiffAt ℝ ∞ (g j) x)
    {f : ρ → W → ℝ} (hf : ∀ j, ∀ y ∈ S j, J y ∈ D j → ContDiffAt ℝ ∞ (f j) y)
    (ht : ∀ j, ∀ y ∈ S j, J y ∈ D j →
      (3 * ε) • (Ω j (J y)).submatrix (Fin.natAdd p) (Fin.natAdd p) ≤
        (α j (J y)).submatrix (Fin.natAdd p) (Fin.natAdd p) +
        levi (fun t ↦ f j t + g j (J t)) y) :
    ∃ R U B : ρ → Set V,
      (∀ j, IsOpen (R j) ∧ IsOpen (U j) ∧ IsOpen (B j) ∧ K j ⊆ R j ∧
        IsCompact (closure (R j)) ∧ closure (R j) ⊆ U j ∧
        IsCompact (closure (U j)) ∧ closure (U j) ⊆ B j ∧ B j ⊆ D j ∧
        ∀ x ∈ B j, J (P x) ∈ D j) ∧
      ∀ᶠ A : ℝ in atTop, 0 < A ∧ ∀ j, ∀ x ∈ B j, P x ∈ S j →
        ContDiffAt ℝ ∞ (normalExtension P N (f j) (g j) A) x ∧
        (2 * ε) • Ω j x ≤ α j x + levi (normalExtension P N (f j) (g j) A) x := by
  choose B ho hKB hBD hQ hA using fun j ↦
    exists_normal_extension P J N tangentIncl_tangentCoords (hK j) (hD j) (hKD j)
      (fun x hx ↦ (normalCoords_eq_zero x).mpr (hKN j x hx)) hε (hα j) (hΩ j)
      (g := g j) (fun x hx ↦ (hg j x hx).of_le (by simp))
  choose R U hR hU hKR hRc hRU hUc hUB using fun j ↦
    exists_nested_chart_sets (hK j) (ho j) (hKB j)
  refine ⟨R, U, B, fun j ↦ ⟨hR j, hU j, ho j, hKR j, hRc j, hRU j, hUc j,
    hUB j, hBD j, hQ j⟩, ?_⟩
  refine (eventually_gt_atTop _).and (eventually_all.mpr fun j ↦ ?_)
  filter_upwards [hA j] with A ha
  intro x hx hs
  refine ⟨contDiffAt_normalExtension N (hf j _ hs (hQ j x hx)) (hg j x (hBD j hx)),
    ha.2 (S j) (f j) (fun y hy hu ↦ (hf j y hy hu).of_le (by simp)) ?_ x hx hs⟩
  intro y hy hu w
  have h := lineValue_le_of_le (ht j y hy hu) w
  rw [lineValue_smul, lineValue_add] at h
  rw [lineValue_tangentIncl, lineValue_tangentIncl]
  exact h

end KAWA.CT
