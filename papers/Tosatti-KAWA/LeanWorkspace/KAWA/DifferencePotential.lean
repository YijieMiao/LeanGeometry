module

public import LeanWorkspace.KAWA.MetricEquivalence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # The difference equation and the two tilted extrema in KAWA §3.2 -/

public section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "M(" m ")" => Matrix (Fin m) (Fin m) ℂ
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ}

open scoped ComplexOrder MatrixOrder
variable {χ : ↥(closedForms n X)} {ε S : ℝ} {u : X → ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- The difference PDE requires neither equality of the initial values nor uniqueness. -/
theorem potential_difference_heat {B : ℝ → ↥(closedForms n X)} {φ₁ φ₂ : ℝ → FunR} (Ω : PositiveVolume n X)
    (h₁ : ∀ t ∈ Ico 0 T, IsKahler (B t + ddC n X (φ₁ t)))
    (h₂ : ∀ t ∈ Ico 0 T, IsKahler (B t + ddC n X (φ₂ t)))
    (hd₁ : ∀ t ∈ Ico 0 T, ∀ x : X, HasDerivWithinAt (fun s ↦ φ₁ s x)
      (kahlerLog (B t + ddC n X (φ₁ t)) Ω x) (Ico 0 T) t)
    (hd₂ : ∀ t ∈ Ico 0 T, ∀ x : X, HasDerivWithinAt (fun s ↦ φ₂ s x)
      (kahlerLog (B t + ddC n X (φ₂ t)) Ω x) (Ico 0 T) t) :
    let ψ := fun s ↦ φ₂ s - φ₁ s
    let a := fun s ↦ B s + ddC n X (φ₁ s)
    ∀ t (ht : t ∈ Ico 0 T), IsKahler (a t + ddC n X (ψ t)) ∧
      ∀ x : X, HasDerivWithinAt (fun s ↦ ψ s x)
        (kahlerLog (a t + ddC n X (ψ t)) (kahlerVolume (a t) (h₁ t ht)) x)
          (Ico 0 T) t := by
  intro ψ a t ht
  have eq : a t + ddC n X (ψ t) = B t + ddC n X (φ₂ t) := by
    unfold a ψ
    rw [map_sub]
    abel
  rw [eq]
  refine ⟨h₂ t ht,fun x ↦ ?_⟩
  rw [kahlerLog_eq (h₂ t ht), volumeLogRatio_sub _ _ Ω, ← kahlerLog_eq (h₂ t ht) Ω,
    ← kahlerLog_eq (h₁ t ht) Ω]
  exact (hd₂ t ht x).sub (hd₁ t ht x)

/-- Extract the strict location of both extrema from the independent comparison theorem. -/
theorem potential_difference_extrema {B : ℝ → ↥(closedForms n X)} {φ₁ φ₂ : ℝ → FunR} (Ω : PositiveVolume n X)
    (hc₁ : ContinuousOn (fun p : X × ℝ ↦ φ₁ p.2 p.1) (univ ×ˢ Ico 0 T))
    (hc₂ : ContinuousOn (fun p : X × ℝ ↦ φ₂ p.2 p.1) (univ ×ˢ Ico 0 T))
    (hi : φ₁ 0 = φ₂ 0)
    (h₁ : ∀ t ∈ Ico 0 T, IsKahler (B t + ddC n X (φ₁ t)))
    (h₂ : ∀ t ∈ Ico 0 T, IsKahler (B t + ddC n X (φ₂ t)))
    (hd₁ : ∀ t ∈ Ico 0 T, ∀ x : X, HasDerivWithinAt (fun s ↦ φ₁ s x)
      (kahlerLog (B t + ddC n X (φ₁ t)) Ω x) (Ico 0 T) t)
    (hd₂ : ∀ t ∈ Ico 0 T, ∀ x : X, HasDerivWithinAt (fun s ↦ φ₂ s x)
      (kahlerLog (B t + ddC n X (φ₂ t)) Ω x) (Ico 0 T) t) :
    let ψ := fun s x ↦ φ₂ s x - φ₁ s x
    ∀ ε : ℝ, 0 < ε → ∀ S ∈ Ioo 0 T, ∀ t ∈ Icc 0 S, ∀ x : X,
      |ψ t x| ≤ ε * t ∧ (ψ t x - ε * t = 0 ↔ t = 0) ∧ (ψ t x + ε * t = 0 ↔ t = 0) := by
  intro ψ ε hε S hS t ht x
  have sub : Ioo 0 T ⊆ Ico 0 T := fun _ h ↦ ⟨h.1.le,h.2⟩
  have eq := parabolic_potential_unique Ω hc₁ hc₂ hi (fun t h ↦ h₁ t (sub h))
    (fun t h ↦ h₂ t (sub h))
    (fun t h y ↦ ((hd₁ t (sub h) y).hasDerivAt (Ico_mem_nhds h.1 h.2)).hasDerivWithinAt)
    (fun t h y ↦ ((hd₂ t (sub h) y).hasDerivAt (Ico_mem_nhds h.1 h.2)).hasDerivWithinAt)
    t ⟨ht.1,ht.2.trans_lt hS.2⟩
  simp only [ψ,eq,sub_self,abs_zero,zero_sub,neg_eq_zero,zero_add,mul_eq_zero,hε.ne',
    false_or,iff_self,and_true]
  exact mul_nonneg hε.le ht.1

end KAWA
