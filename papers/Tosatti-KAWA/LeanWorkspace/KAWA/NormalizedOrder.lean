module

public import LeanWorkspace.KAWA.NormalizedUpper
import Mathlib.Tactic.Linarith

/-! # KAWA pp. 42–43, comparison of normalized potentials

At a positive-time maximum of the difference only the two evolving metrics
need to be positive. No condition on the difference of the potentials
perturbing the larger background is used.
-/

public section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology ComplexOrder MatrixOrder

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
variable [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯
variable {w₀ b₀ χ : ↥(closedForms n X)} {w b v : ℝ → ↥(closedForms n X)}

private theorem order_log_at_max {a d : ↥(closedForms n X)} {f g : FunR}
    {t : ℝ} (Ω : PositiveVolume n X)
    (hle : ∀ (e : Chart n X) z, z ∈ e.val.target → metricMatrix w₀ e z ≤ metricMatrix b₀ e z)
    (ha : a = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X f)
    (hd : d = Real.exp (-t) • b₀ + (1 - Real.exp (-t)) • χ + ddC n X g)
    (hp : IsKahler a) {x : X} (hm : ∀ y : X, f y - g y ≤ f x - g x) :
    kahlerLog a Ω x ≤ kahlerLog d Ω x := by
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  have hz : e.val x ∈ e.val.target := e.val.map_source (mem_chart_source _ _)
  have hmax : IsLocalMax (⇑(f - g)) x := Eventually.of_forall hm
  have hdiff : metricMatrix (ddC n X (f - g)) e (e.val x) ≤ 0 := by
    rw [metricMatrix_ddC _ e hz]
    exact (smooth_maximum (f - g).contMDiff hmax).1
  have hH : metricMatrix (ddC n X f) e (e.val x) ≤ metricMatrix (ddC n X g) e (e.val x) := by
    have hh := metricMatrix_add (ddC n X (f - g)) (ddC n X g) e (e.val x)
    rw [← map_add, sub_add_cancel] at hh
    rw [hh]
    exact add_le_of_nonpos_left hdiff
  have horder : metricMatrix a e (e.val x) ≤ metricMatrix d e (e.val x) := by
    rw [ha, hd]
    simp only [metricMatrix_add, metricMatrix_smul]
    exact add_le_add (add_le_add_left
      (smul_le_smul_of_nonneg_left (hle e _ hz) (Real.exp_pos _).le) _) hH
  have hdet := det_le_det_of_posDef (metricMatrix_posDef hp e hz) horder
  have hΩ := Ω.positive e _ hz
  exact Real.log_le_log (div_pos (mul_pos (factorial_pos_real n)
    (metricMatrix_det_pos hp e hz)) hΩ)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Complex.le_def.mp hdet).1 (factorial_pos_real n).le) hΩ.le)

/-- Monotonicity in the initial metric for the normalized equation (5.3).
The reference class representative and the volume form are common to both solutions. -/
theorem normalized_potential_mono {φ ψ : ℝ → FunR} (Ω : PositiveVolume n X)
    (hle : ∀ (e : Chart n X) z, z ∈ e.val.target → metricMatrix w₀ e z ≤ metricMatrix b₀ e z)
    (hi : φ 0 = 0)
    (H : ∀ T : ℝ, 0 < T →
      SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
      ∀ t ∈ Ico 0 T,
        w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
        IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
          (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t)
    (hj : ψ 0 = 0)
    (G : ∀ T : ℝ, 0 < T →
      SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) T ∧
      ∀ t ∈ Ico 0 T,
        b t = Real.exp (-t) • b₀ + (1 - Real.exp (-t)) • χ + ddC n X (ψ t) ∧
        IsKahler (b t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ ψ s x)
          (kahlerLog (b t) Ω x - ψ t x) (Ico 0 T) t) :
    ∀ t : ℝ, 0 ≤ t → ∀ x : X, (φ t x : ℝ) ≤ ψ t x := by
  intro t ht x
  have hT := add_pos_of_nonneg_of_pos ht zero_lt_one
  obtain ⟨hs,he⟩ := H (t+1) hT
  obtain ⟨hs',he'⟩ := G (t+1) hT
  have hsub : Icc 0 t ⊆ Ico 0 (t+1) := fun _ hu ↦ ⟨hu.1, hu.2.trans_lt (lt_add_one t)⟩
  have hc := (hs.continuousOn.sub hs'.continuousOn).mono (prod_mono_right hsub)
  obtain ⟨⟨z,u⟩, hu, hm⟩ := (isCompact_univ.prod isCompact_Icc).exists_isMaxOn
    ⟨(x,t), mem_univ x, ht, le_rfl⟩ hc
  have hu' : u ∈ Icc 0 t := hu.2
  have hmax (y : X) (s : ℝ) (hs : s ∈ Icc 0 t) : φ s y - ψ s y ≤ φ u z - ψ u z :=
    hm (show (y,s) ∈ (univ : Set X) ×ˢ Icc 0 t from ⟨mem_univ y, hs⟩)
  apply sub_nonpos.mp
  refine (hmax x t ⟨ht, le_rfl⟩).trans ?_
  rcases hu'.1.eq_or_lt with hz | hp
  · rw [← hz, hi, hj, sub_self]
  obtain ⟨ha,hk,hd⟩ := he u (hsub hu')
  obtain ⟨hb,_,hd'⟩ := he' u (hsub hu')
  have hder := ((hd z).sub (hd' z)).hasDerivAt (Ico_mem_nhds hp (hsub hu').2)
  have hnonneg := left_deriv_nonneg_at_max hp hder.hasDerivWithinAt
    (fun s h ↦ hmax z s ⟨h.1, h.2.trans hu'.2⟩)
  have hl := order_log_at_max Ω hle ha hb hk (x := z) (fun y ↦ hmax y u hu')
  linarith only [hl, hnonneg]

/-- A potential from the sum of the initial metrics dominates each of the
two original potentials, with the same choices of χ and Ω. -/
theorem normalized_potential_sum {φ ψ ξ : ℝ → FunR} (Ω : PositiveVolume n X)
    (hi : φ 0 = 0)
    (H : ∀ T : ℝ, 0 < T →
      SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
      ∀ t ∈ Ico 0 T,
        w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
        IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
          (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t)
    (hj : ψ 0 = 0)
    (G : ∀ T : ℝ, 0 < T →
      SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) T ∧
      ∀ t ∈ Ico 0 T,
        b t = Real.exp (-t) • b₀ + (1 - Real.exp (-t)) • χ + ddC n X (ψ t) ∧
        IsKahler (b t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ ψ s x)
          (kahlerLog (b t) Ω x - ψ t x) (Ico 0 T) t)
    (hk : ξ 0 = 0)
    (K : ∀ T : ℝ, 0 < T →
      SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ξ p.2 p.1) T ∧
      ∀ t ∈ Ico 0 T,
        v t = Real.exp (-t) • (w₀ + b₀) + (1 - Real.exp (-t)) • χ + ddC n X (ξ t) ∧
        IsKahler (v t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ ξ s x)
          (kahlerLog (v t) Ω x - ξ t x) (Ico 0 T) t) :
    ∀ t : ℝ, 0 ≤ t → ∀ x : X, (φ t x : ℝ) ≤ ξ t x ∧ (ψ t x : ℝ) ≤ ξ t x := by
  obtain ⟨he,hp,_⟩ := (H 1 one_pos).2 0 ⟨le_rfl, one_pos⟩
  obtain ⟨he',hp',_⟩ := (G 1 one_pos).2 0 ⟨le_rfl, one_pos⟩
  rw [he, hi] at hp
  rw [he', hj] at hp'
  simp only [neg_zero, Real.exp_zero, one_smul, sub_self, zero_smul,
    add_zero, map_zero] at hp hp'
  intro t ht x
  constructor
  · refine normalized_potential_mono Ω ?_ hi H hk K t ht x
    intro e z hz
    rw [metricMatrix_add]
    exact le_add_of_nonneg_right (metricMatrix_posDef hp' e hz).posSemidef.nonneg
  · refine normalized_potential_mono Ω ?_ hj G hk K t ht x
    intro e z hz
    rw [metricMatrix_add]
    exact le_add_of_nonneg_left (metricMatrix_posDef hp e hz).posSemidef.nonneg

/-- For the same initial metric the normalized potential is unique on
the time half-line. No condition is imposed on negative-time representatives. -/
theorem normalized_potential_unique {φ ψ : ℝ → FunR} (Ω : PositiveVolume n X)
    (hi : φ 0 = 0)
    (H : ∀ T : ℝ, 0 < T →
      SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
      ∀ t ∈ Ico 0 T,
        w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
        IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
          (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t)
    (hj : ψ 0 = 0)
    (G : ∀ T : ℝ, 0 < T →
      SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) T ∧
      ∀ t ∈ Ico 0 T,
        b t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (ψ t) ∧
        IsKahler (b t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ ψ s x)
          (kahlerLog (b t) Ω x - ψ t x) (Ico 0 T) t) :
    ∀ t : ℝ, 0 ≤ t → φ t = ψ t := by
  intro t ht
  exact ContMDiffMap.ext fun x ↦ le_antisymm
    (normalized_potential_mono Ω (fun _ _ _ ↦ le_rfl) hi H hj G t ht x)
    (normalized_potential_mono Ω (fun _ _ _ ↦ le_rfl) hj G hi H t ht x)

end KAWA
