module

public import LeanGeometry.Geometry.Kahler.PositiveForms
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases

/-! # A uniform quadratic lower bound on compact subsets of a holomorphic chart -/

public section
namespace KAWA.Mass
open Set Complex
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

/-- One positive constant controls all directions at all points of `K`.
The unit sphere and the compact set are both allowed to be empty. -/
theorem exists_coercive (hp : IsKahler p) (e : Chart n X)
    {K : Set V} (hK : IsCompact K) (hs : K ⊆ e.val.target) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K, ∀ v : V, c * ‖v‖ ^ 2 ≤ p.val e z ![v, I • v] := by
  let W := V [⋀^Fin 2]→L[ℝ] ℝ
  have hcont : ContinuousOn (p.val e) K :=
    fun z hz ↦ (p.property.2.1 e z (hs hz)).1.continuousAt.continuousWithinAt
  have hf : Continuous (fun q : W × V ↦ q.1 ![q.2, I • q.2]) := by
    apply continuous_fst.eval
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_snd
    · change Continuous (fun q : W × V ↦ I • q.2)
      exact (continuous_snd : Continuous (Prod.snd : W × V → V)).const_smul I
  have hprod := (hK.image_of_continuousOn hcont).prod (isCompact_sphere (0 : V) 1)
  obtain ⟨c, hc, hl⟩ := hprod.exists_forall_le' hf.continuousOn (a := 0) (by
    rintro ⟨B, v⟩ ⟨⟨z, hz, rfl⟩, hv⟩
    exact hp e z (hs hz) v
      (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hv).trans_ne one_ne_zero)))
  refine ⟨c, hc, fun z hz v ↦ ?_⟩
  by_cases hv : v = 0
  · subst v
    rw [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, smul_zero,
      (p.val e z).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)]
  have hunit := hl (p.val e z, ‖v‖⁻¹ • v) ⟨⟨z, hz, rfl⟩,
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv)⟩
  have hscale (u : V) : p.val e z ![‖v‖ • u, I • ‖v‖ • u] =
      ‖v‖ ^ 2 * p.val e z ![u, I • u] := by
    have he : ![‖v‖ • u, I • ‖v‖ • u] = fun i ↦ ‖v‖ • (![u, I • u] : Fin 2 → V) i := by
      funext i
      fin_cases i
      · rfl
      · exact smul_comm I ‖v‖ u
    rw [he, (p.val e z).map_smul_univ (fun _ ↦ ‖v‖), Fin.prod_univ_two, smul_eq_mul, sq]
  have hh := mul_le_mul_of_nonneg_left hunit (sq_nonneg ‖v‖)
  rw [← hscale, smul_inv_smul₀ (norm_ne_zero_iff.mpr hv), mul_comm _ c] at hh
  exact hh

end KAWA.Mass
