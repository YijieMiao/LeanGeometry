module

public import LeanWorkspace.KAWA.BarrierWeight
import Mathlib.Tactic.Linarith

/-! # KAWA Lemmas 4.10, 4.11 and Proposition 4.15 directly for equation (4.1)

A barrier is supplied as in the statements, without requiring a proof of its
construction. At a pole the lower estimate on the speed and potential is
vacuous. The density and weighted trace statements also hold at these points.
-/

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

/-- Lemma 4.10, including the right derivative at zero and every chart density. -/
theorem scalar_singular_speed_volume (hT : 0 < T) (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ)
    (ψ : X → WithBot ℝ) (hψ : UpperSemicontinuous ψ) (hneg : ∀ x, ψ x ≤ 0)
    (hs : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → ψ (e.val.symm z) ≠ ⊥ →
      ε • metricMatrix w₀ e z ≤ metricMatrix (w₀ + T • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℝ → FunR),
      SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T → φ 0 = 0 →
      (∀ t ∈ Ico 0 T, IsKahler (w₀ + t • χ + ddC n X (φ t)) ∧
        ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
          (kahlerLog (w₀ + t • χ + ddC n X (φ t)) Ω x) (Ico 0 T) t) →
      ∀ t ∈ Ico 0 T,
        (∀ (x : X) (a : ℝ), ψ x = (a : WithBot ℝ) →
          C * a - C ≤ derivWithin (fun s ↦ φ s x) (Ico 0 T) t) ∧
        ∀ (e : Chart n X) z, z ∈ e.val.target →
          C⁻¹ * singularExp (ψ (e.val.symm z)) ^ C * (kahlerVolume w₀ h₀).density e z ≤
            (Nat.factorial n : ℝ) * (metricMatrix (w₀ + t • χ + ddC n X (φ t)) e z).det.re := by
  obtain ⟨hu,hn,hb,hreg,H⟩ := singular_weight_data ψ hψ hneg hs hbar
  obtain ⟨C,hC,h⟩ := singular_speed_volume hT h₀ Ω hχ hu hn hb hreg hε H
  refine ⟨C,hC,?_⟩
  intro φ hf hi he t ht
  have hw := scalar_solution_is_flow hT Ω hχ hf hi he
  obtain ⟨hd,hv⟩ := h _ hw t ht
  constructor
  · intro x a ha
    have hp : 0 < singularExp (ψ x) := by rw [ha,singularExp_coe]; exact Real.exp_pos _
    have ht' := hd x hp
    rw [(flowPotential_deriv hw.1 hw.2.2.choose Ω ht x).derivWithin
      (uniqueDiffOn_Ico 0 T t ht), Function.comp_apply, ha, singularExp_coe, Real.log_exp] at ht'
    rw [((he t ht).2 x).derivWithin (uniqueDiffOn_Ico 0 T t ht)]
    exact ht'
  · intro e z hz
    rw [← kahlerVolume_apply (he t ht).1 e hz]
    exact hv e z hz

/-- Lemma 4.11 with a finite formulation at all poles. -/
theorem scalar_singular_trace (hT : 0 < T) (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ)
    (ψ : X → WithBot ℝ) (hψ : UpperSemicontinuous ψ) (hneg : ∀ x, ψ x ≤ 0)
    (hs : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → ψ (e.val.symm z) ≠ ⊥ →
      ε • metricMatrix w₀ e z ≤ metricMatrix (w₀ + T • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℝ → FunR),
      SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T → φ 0 = 0 →
      (∀ t ∈ Ico 0 T, IsKahler (w₀ + t • χ + ddC n X (φ t)) ∧
        ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
          (kahlerLog (w₀ + t • χ + ddC n X (φ t)) Ω x) (Ico 0 T) t) →
      ∀ t ∈ Ico 0 T, ∀ x : X,
        singularExp (ψ x) ^ C * metricTrace h₀ (w₀ + t • χ + ddC n X (φ t)) x ≤ C ∧
        (∀ a : ℝ, ψ x = (a : WithBot ℝ) →
          metricTrace h₀ (w₀ + t • χ + ddC n X (φ t)) x ≤ C * Real.exp (-C * a)) := by
  obtain ⟨hu,hn,hb,hreg,H⟩ := singular_weight_data ψ hψ hneg hs hbar
  obtain ⟨C,hC,h⟩ := singular_trace_bound hT h₀ Ω hχ hu hn hb hreg hε H
  refine ⟨C,hC,?_⟩
  intro φ hf hi he t ht x
  obtain ⟨hw,hx⟩ := h _ (scalar_solution_is_flow hT Ω hχ hf hi he) t ht x
  refine ⟨hw,?_⟩
  intro a ha
  simp only [Function.comp_apply,ha,singularExp_coe,Real.log_exp] at hx
  exact hx (Real.exp_pos a)

/-- Proposition 4.15. The input barrier need not already be normalized. -/
theorem scalar_singular_potential (hT : 0 < T) (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ)
    (ψ : X → WithBot ℝ) (hψ : UpperSemicontinuous ψ)
    (hs : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → ψ (e.val.symm z) ≠ ⊥ →
      ε • metricMatrix w₀ e z ≤ metricMatrix (w₀ + T • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z)) :
    ∀ ν : ℝ, 0 < ν → ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℝ → FunR),
      SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T → φ 0 = 0 →
      (∀ t ∈ Ico 0 T, IsKahler (w₀ + t • χ + ddC n X (φ t)) ∧
        ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
          (kahlerLog (w₀ + t • χ + ddC n X (φ t)) Ω x) (Ico 0 T) t) →
      ∀ t ∈ Ico 0 T, ∀ (x : X) (a : ℝ), ψ x = (a : WithBot ℝ) → ν * a - C ≤ φ t x := by
  intro ν hv
  obtain ⟨b,u,hb,hu,hb',_,_,hp,he⟩ :=
    singular_normalized_weight hψ (fun x hx ↦ (hs x hx).1)
  obtain ⟨hreg,H⟩ := singular_weight_hessian ψ b hs hp he hbar
  obtain ⟨C,hC,h⟩ := singular_potential_lower hT h₀ Ω hχ hu (fun x ↦ (hb' x).1)
    (fun x ↦ (hb' x).2) hreg hε H ν hv
  refine ⟨C+ν*b,add_pos hC (mul_pos hv hb),?_⟩
  intro φ hf hi hφ t ht x a ha
  have hw := scalar_solution_is_flow hT Ω hχ hf hi hφ
  have hx : ψ x ≠ ⊥ := by rw [ha]; exact WithBot.coe_ne_bot
  have he' := (he x hx).self_of_nhds
  rw [ha,WithBot.unbotD_coe] at he'
  have hfinal := h _ hw t ht x ((hp x).mpr hx)
  rw [he'] at hfinal
  rw [flowPotential_eq_of_deriv hw.1 hw.2.2.choose Ω hi (fun s hs ↦ (hφ s hs).2) ht]
  linarith only [hfinal]

end KAWA
