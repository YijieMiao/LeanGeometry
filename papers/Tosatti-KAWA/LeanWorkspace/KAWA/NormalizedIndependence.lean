module

public import LeanWorkspace.KAWA.NormalizedLimit
public import LeanWorkspace.KAWA.NormalizedComparison
import LeanWorkspace.KAWA.SpeedBarrier
import Mathlib.Tactic.Abel

/-! # Independence of the limiting potential in KAWA Theorem 5.3

A single barrier for the first initial metric suffices. Openness gives
a new positive coefficient for the second metric on the same regular
locus. Comparing the two solutions in both orders then identifies the
pointwise limits, with the background volume and its Ricci form fixed.
-/

public section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology ComplexOrder MatrixOrder

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ b₀ χ : ↥(closedForms n X)} {w b : ℝ → ↥(closedForms n X)} {ε : ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- The pointwise limit on the pole complement is independent of the initial metric. -/
theorem normalized_limit_independent {φ ξ : ℝ → FunR}
    (h₀ : IsKahler w₀) (hb₀ : IsKahler b₀) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (ψ : X → WithBot ℝ) (hψ : UpperSemicontinuous ψ)
    (hneg : ∀ x, ψ x ≤ 0)
    (hs : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → ψ (e.val.symm z) ≠ ⊥ →
      ε • metricMatrix w₀ e z ≤ metricMatrix χ e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z))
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
          (kahlerLog (b t) Ω x - ξ t x) (Ico 0 T) t) :
    ∃ L : {x : X // ψ x ≠ ⊥} → ℝ, UpperSemicontinuous L ∧
      ∀ x : {x : X // ψ x ≠ ⊥},
        Tendsto (fun t ↦ φ t x.val) atTop (𝓝 (L x)) ∧
        Tendsto (fun t ↦ ξ t x.val) atTop (𝓝 (L x)) := by
  obtain ⟨r,hr,hpos⟩ := negative_background_time (h₀.smul hε) b₀
  have hr' := neg_pos.mpr hr
  have horder (e : Chart n X) (z : V(n)) (hz : z ∈ e.val.target) :
      (-r) • metricMatrix b₀ e z ≤ ε • metricMatrix w₀ e z := by
    have h := (metricMatrix_posDef hpos e hz).posSemidef.nonneg
    rw [metricMatrix_add, metricMatrix_smul, metricMatrix_smul] at h
    rw [← sub_nonneg, neg_smul, sub_neg_eq_add]
    exact h
  obtain ⟨_,_,hL⟩ := normalized_limit_on_regular h₀ Ω hχ ψ hψ hneg hs hε hbar
  obtain ⟨_,_,hM⟩ := normalized_limit_on_regular hb₀ Ω hχ ψ hψ hneg hs hr'
    (fun e z hz hx ↦ (horder e z hz).trans (hbar e z hz hx))
  obtain ⟨L,husc,hφ⟩ := hL w φ hi H
  obtain ⟨M,_,hξ⟩ := hM b ξ hj G
  have hshift : w₀ + (1 : ℝ) • (χ - w₀) = χ := by rw [one_smul]; abel
  obtain ⟨hu,hn,hb,hreg,hweight⟩ := singular_weight_data (w₀ := w₀) (χ := χ - w₀)
    (T := 1) (ε := ε) ψ hψ hneg hs (by rw [hshift]; exact hbar)
  rw [hshift] at hweight
  refine ⟨L,husc,fun x ↦ ⟨(hφ x).1,?_⟩⟩
  have hx : 0 < (singularExp ∘ ψ) x.val := singularExp_pos_iff.mpr x.property
  have hML := normalized_limit_le hb₀ Ω hχ hu hn hb hreg hr'
    (fun e z hz hy ↦ (horder e z hz).trans (hweight e z hz hy))
    hi H hj G x.val hx (hφ x).1 (hξ x).1
  have hLM := normalized_limit_le h₀ Ω hχ hu hn hb hreg hε hweight
    hj G hi H x.val hx (hξ x).1 (hφ x).1
  rw [le_antisymm hLM hML]
  exact (hξ x).1

end KAWA
