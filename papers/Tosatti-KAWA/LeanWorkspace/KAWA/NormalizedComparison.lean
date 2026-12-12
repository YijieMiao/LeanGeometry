module

public import LeanWorkspace.KAWA.NormalizedMix
public import LeanWorkspace.KAWA.AsymptoticComparison
public import LeanWorkspace.KAWA.NormalizedUpper
import Mathlib.Tactic.Linarith

/-! # Comparing limiting potentials, independently of a total volume identity
First fix δ and pass to the limit as t tends to infinity, allowing the starting
time to depend on δ. Only then let δ tend to zero from the right. -/

public section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology ComplexOrder MatrixOrder

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
variable [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯
variable {w₀ b₀ χ : ↥(closedForms n X)} {w b : ℝ → ↥(closedForms n X)}
  {u : X → ℝ} {ε δ t : ℝ}

theorem normalized_limit_le {φ ξ : ℝ → FunR}
    (h₀ : IsKahler b₀) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (hu : Continuous u) (hn : ∀ x, 0 ≤ u x)
    (hb : ∀ x, u x ≤ 1)
    (hreg : ∀ x, 0 < u x → ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ u) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → 0 < u (e.val.symm z) →
      ε • metricMatrix b₀ e z ≤ metricMatrix χ e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ u) ∘ e.val.symm)) z))
    (hi : φ 0 = 0)
    (H : ∀ T : ℝ, 0 < T →
      SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
      ∀ t ∈ Ico 0 T,
        w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
        IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
          (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t)
    (hj : ξ 0 = 0)
    (G : ∀ T : ℝ, 0 < T →
      SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ξ p.2 p.1) T ∧
      ∀ t ∈ Ico 0 T,
        b t = Real.exp (-t) • b₀ + (1 - Real.exp (-t)) • χ + ddC n X (ξ t) ∧
        IsKahler (b t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ ξ s x)
          (kahlerLog (b t) Ω x - ξ t x) (Ico 0 T) t)
    (x : X) (hx : 0 < u x) {L M : ℝ}
    (hl : Tendsto (fun t ↦ φ t x) atTop (𝓝 L))
    (hm : Tendsto (fun t ↦ ξ t x) atTop (𝓝 M)) : M ≤ L := by
  obtain ⟨C,hC,h⟩ := normalized_mix_at_max h₀ Ω hχ hu hn hb hreg hε hbar hi H hj G
  have hbound (δ : ℝ) (hδ : δ ∈ Ioo (0 : ℝ) 1) :
      (1-δ) * M - L + δ * Real.log (u x) ≤ C * δ - n * Real.log (1-δ) := by
    obtain ⟨S,hS,hs⟩ := h δ hδ
    let f := fun (t : ℝ) (y : X) ↦ (1-δ) * ξ t y - φ t y
    let d := fun (t : ℝ) (y : X) ↦ (1-δ) * (kahlerLog (b t) Ω y - ξ t y) -
      (kahlerLog (w t) Ω y - φ t y)
    let K := C * δ - n * Real.log (1-δ)
    have hK : 0 ≤ K := sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg n) (Real.log_nonpos (sub_nonneg.mpr hδ.2.le)
        (sub_le_self _ hδ.1.le))).trans (mul_nonneg hC.le hδ.1.le))
    have hc (T : ℝ) (hT : 0 ≤ T) :
        ContinuousOn (fun p : X × ℝ ↦ f p.2 p.1) (univ ×ˢ Icc 0 T) := by
      have hT' := add_pos_of_nonneg_of_pos hT one_pos
      have hsub : Icc 0 T ⊆ Ico 0 (T+1) := fun _ ht ↦ ⟨ht.1,ht.2.trans_lt (lt_add_one _)⟩
      exact ((continuousOn_const.mul (G _ hT').1.continuousOn).sub
        (H _ hT').1.continuousOn).mono (prod_mono_right hsub)
    have hd (t : ℝ) (ht : 0 < t) (y : X) : HasDerivAt (fun r ↦ f r y) (d t y) t := by
      have hT := add_pos ht one_pos
      have ht' : t ∈ Ico 0 (t+1) := ⟨ht.le, lt_add_one _⟩
      exact (((((G _ hT).2 t ht').2.2 y).const_mul (1-δ)).fun_sub
        (((H _ hT).2 t ht').2.2 y)).hasDerivAt (Ico_mem_nhds ht ht'.2)
    have ha (t : ℝ) (ht : S ≤ t) (y : X) (hy : 0 < u y)
        (hmax : ∀ z, 0 < u z → f t z + δ * Real.log (u z) ≤ f t y + δ * Real.log (u y)) :
        d t y + f t y + δ * Real.log (u y) ≤ K := by
      have h' := hs t ht y hy (by
        intro z hz
        have hh := hmax z hz
        unfold f at hh
        linarith only [hh])
      unfold d f K
      linarith only [h']
    obtain ⟨D,_,hD⟩ := asymptotic_comparison hu hb hδ.1 hS hK hc hd ha
    have hleft := ((hm.const_mul (1-δ)).sub hl).add_const (δ * Real.log (u x))
    have hright := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul D).const_add K
    rw [mul_zero,add_zero] at hright
    exact le_of_tendsto_of_tendsto hleft hright
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hD t ht x hx)
  have h0 : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h1 := h0.const_sub 1
  have hl' := ((h1.mul_const M).sub_const L).add (h0.mul_const (Real.log (u x)))
  have hr' := (h0.const_mul C).sub ((h1.log (by norm_num)).const_mul (n:ℝ))
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioo (0:ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  have hh := le_of_tendsto_of_tendsto hl' hr' (he.mono hbound)
  simpa using hh

end KAWA
