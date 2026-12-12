module

public import LeanWorkspace.KAWA.FiniteTime
import LeanWorkspace.KAWA.FlowJets
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Uniform bounded approximation and the forward estimate in KAWA §4.3

The approximation criterion from the paragraph following Conjecture 4.13
is expressed without currents. All estimates here concern actual solutions
on an arbitrary finite interval. No general existence theorem is used.
-/

public section

namespace KAWA

open Set Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ α β χ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- The constant is fixed before the approximation tolerance. -/
@[expose] def BoundedApprox (w₀ α : ↥(closedForms n X)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ η : FunR,
    IsKahler (α + ddC n X η + ε • w₀) ∧ ∀ x : X, |η x| ≤ C

/-- Equivalence to the weak pointwise inequality and the spatial supremum
in the notes. The same constant works in both directions. -/
theorem boundedApprox_iff_weak (h₀ : IsKahler w₀) : BoundedApprox w₀ α ↔
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ η : FunR,
      (∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : Fin n → ℂ,
        -ε * w₀.val e z ![v, Complex.I • v] ≤
        (α + ddC n X η).val e z ![v, Complex.I • v]) ∧
      (⨆ x : X, |η x|) ≤ C := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun ε hε ↦ ?_⟩
    obtain ⟨η, hp, hb⟩ := h ε hε
    refine ⟨η, ?_, ?_⟩
    · intro e z hz v
      by_cases hv : v = 0
      · subst v
        rw [ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) (by rfl),
          ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) (by rfl), mul_zero]
      rw [neg_mul, neg_le_iff_add_nonneg]
      exact (hp e z hz v hv).le
    · by_cases hX : Nonempty X
      · exact ciSup_le hb
      · have h : IsEmpty X := not_nonempty_iff.mp hX
        simpa using hC.le
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun ε hε ↦ ?_⟩
    obtain ⟨η, hp, hb⟩ := h (ε / 2) (half_pos hε)
    refine ⟨η, ?_, fun x ↦ ?_⟩
    · intro e z hz v hv
      change 0 < (α + ddC n X η).val e z ![v, Complex.I • v] +
        ε * w₀.val e z ![v, Complex.I • v]
      linarith only [hp e z hz v, mul_pos hε (h₀ e z hz v hv)]
    · have hc : Continuous (fun y ↦ |η y|) := η.contMDiff.continuous.abs
      exact (le_ciSup (isCompact_range hc).bddAbove x).trans hb

/-- Changing the representative adds a single fixed smooth potential,
whose norm contributes only a fixed amount to the uniform bound. -/
theorem BoundedApprox.congr (ha : BoundedApprox w₀ α) (h : classOf n X α = classOf n X β) :
    BoundedApprox w₀ β := by
  obtain ⟨φ, hφ⟩ := (class_eq_iff n X α β).mp h
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn φ.contMDiff.continuous.continuousOn
  obtain ⟨C, hC, h⟩ := ha
  refine ⟨|M| + C, add_pos_of_nonneg_of_pos (abs_nonneg M) hC, fun ε hε ↦ ?_⟩
  obtain ⟨η, hp, hb⟩ := h ε hε
  refine ⟨φ + η, ?_, fun x ↦ ?_⟩
  · rw [map_add, ← add_assoc, ← hφ]
    exact hp
  · have hx : |φ x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x (mem_univ x)
    exact (abs_add_le (φ x) (η x)).trans (add_le_add (hx.trans (le_abs_self _)) (hb x))

theorem BoundedApprox.nef (ha : BoundedApprox w₀ α) (h₀ : IsKahler w₀) :
    IsNef n X (classOf n X α) := by
  obtain ⟨_, _, h⟩ := ha
  apply (nef_iff n X w₀ α h₀).mpr
  intro ε hε
  obtain ⟨η, hp, _⟩ := h ε hε
  exact ⟨η, hp⟩

/-- The forward implication of the estimate in Proposition 4.14 for the
given flow. A small positive displacement in the χ direction preserves
positivity of εω₀, and the integral potential at T minus this displacement
already meets the required tolerance. -/
theorem bounded_approx_of_lower (h₀ : IsKahler w₀) (hT : 0 < T)
    (hw : IsKahlerRicciFlow w₀ w T) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ)
    (hl : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, ∀ x : X,
      -C ≤ flowPotential hw.1 hw.2.2.choose Ω t x) :
    BoundedApprox w₀ (w₀ + T • χ) := by
  let φ := flowPotential hw.1 hw.2.2.choose Ω
  obtain ⟨L, hL, hl⟩ := hl
  obtain ⟨U, _, hu⟩ := finite_time_upper h₀ Ω hT
  have hb := hu w hw φ (flowPotential_zero hw.1 hw.2.2.choose Ω hT)
    (fun _ ht ↦ flowPotential_deriv hw.1 hw.2.2.choose Ω ht)
  refine ⟨max L U, hL.trans_le (le_max_left _ _), fun ε hε ↦ ?_⟩
  have hnear := eventually_kahler_variation (h₀.smul hε) χ
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hd, hδ, hk⟩ := (hpos.and (((eventually_lt_nhds hT).and hnear).filter_mono
    nhdsWithin_le_nhds)).exists
  have ht : T - δ ∈ Ico (0 : ℝ) T := ⟨(sub_pos.mpr hδ).le, sub_lt_self T hd⟩
  refine ⟨φ (T - δ), ?_, fun x ↦ ?_⟩
  · have he : w (T - δ) = w₀ + (T - δ) • χ + ddC n X (φ (T - δ)) :=
      (flow_equation_iff_integral hw.1 hw.2.2.choose Ω hχ hT).mp
        ⟨hw.2.1, hw.2.2.choose_spec⟩ _ ht
    have heq : w₀ + T • χ + ddC n X (φ (T - δ)) + ε • w₀ =
        w (T - δ) + (ε • w₀ + δ • χ) := by
      rw [he]
      module
    rw [heq]
    exact (hw.2.2.choose _ ht).add hk
  · exact abs_le.mpr ⟨(neg_le_neg (le_max_left L U)).trans (hl _ ht x),
      (hb _ ht x).1.trans (le_max_right _ _)⟩

/-- The smooth semipositive representative case following Conjecture 4.13. -/
theorem bounded_approx_of_semipositive_rep (h₀ : IsKahler w₀)
    (h : classOf n X α = classOf n X β)
    (hp : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : Fin n → ℂ,
      0 ≤ β.val e z ![v, Complex.I • v]) : BoundedApprox w₀ α := by
  apply BoundedApprox.congr _ h.symm
  refine ⟨1, zero_lt_one, fun ε hε ↦ ⟨0, ?_, fun x ↦ ?_⟩⟩
  · rw [map_zero, add_zero]
    exact fun e z hz v hv ↦ add_pos_of_nonneg_of_pos (hp e z hz v) (mul_pos hε (h₀ e z hz v hv))
  · change |(0 : ℝ)| ≤ 1
    simp

theorem bounded_approx_of_kahler_rep (h₀ : IsKahler w₀) (hp : IsKahler β)
    (h : classOf n X α = classOf n X β) : BoundedApprox w₀ α := by
  apply BoundedApprox.congr _ h.symm
  refine ⟨1, zero_lt_one, fun ε hε ↦ ⟨0, ?_, fun x ↦ ?_⟩⟩
  · rw [map_zero, add_zero]
    exact hp.add (h₀.smul hε)
  · change |(0 : ℝ)| ≤ 1
    simp

/-- A change of reference metric affects the required tolerance but leaves
the same bound on all the potentials. -/
theorem BoundedApprox.change_reference (ha : BoundedApprox w₀ α) (hb : IsKahler β) :
    BoundedApprox β α := by
  obtain ⟨C, hC, h⟩ := ha
  refine ⟨C, hC, fun ε hε ↦ ?_⟩
  have hnear := eventually_kahler_variation (hb.smul hε) (-w₀)
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hd, hk⟩ := (hpos.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨η, hp, hη⟩ := h δ hd
  refine ⟨η, ?_, hη⟩
  have heq : α + ddC n X η + ε • β =
      α + ddC n X η + δ • w₀ + (ε • β + δ • (-w₀)) := by module
  rw [heq]
  exact hp.add hk

end KAWA
