module

public import LeanWorkspace.KAWA.NormalizedSpeed
public import LeanWorkspace.KAWA.NormalizedLower
public import LeanWorkspace.KAWA.NormalizedConvergence
import Mathlib.Tactic.Linarith

/-! # Pointwise limits for all solutions of KAWA (5.3)

The domain is the subspace where the given barrier is finite. The constant
is fixed before the choice of solution. The speed sequence may depend on the
point. Only the estimates (5.4)–(5.6) and the potential equation are used.
-/

public section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology ComplexOrder MatrixOrder

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ χ : ↥(closedForms n X)} {ε : ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- Pointwise convergence, an upper semicontinuous limit and a sequence
along which the ordinary time derivative tends to zero, KAWA p. 42. -/
theorem normalized_limit_on_regular (h₀ : IsKahler w₀) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (ψ : X → WithBot ℝ) (hψ : UpperSemicontinuous ψ)
    (hneg : ∀ x, ψ x ≤ 0)
    (hs : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → ψ (e.val.symm z) ≠ ⊥ →
      ε • metricMatrix w₀ e z ≤ metricMatrix χ e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)) (φ : ℝ → FunR), φ 0 = 0 →
      (∀ T : ℝ, 0 < T →
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        ∀ t ∈ Ico 0 T,
          w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
          IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t) →
      ∃ L : {x : X // ψ x ≠ ⊥} → ℝ, UpperSemicontinuous L ∧
        ∀ x : {x : X // ψ x ≠ ⊥},
          Tendsto (fun t ↦ φ t x.val) atTop (𝓝 (L x)) ∧
          (ψ x.val).unbotD 0 - C ≤ L x ∧ L x ≤ C ∧
          (∀ t : ℝ, 0 ≤ t → L x ≤ φ t x.val + C * (2+t) * Real.exp (-t)) ∧
          ∃ seq : ℕ → ℝ, (∀ k : ℕ, seq k ∈ Ioo (k : ℝ) ((k : ℝ)+1)) ∧
            Tendsto seq atTop atTop ∧
            Tendsto (fun k ↦ deriv (fun t ↦ φ t x.val) (seq k)) atTop (𝓝 0) ∧
            Tendsto (fun k ↦ kahlerLog (w (seq k)) Ω x.val) atTop (𝓝 (L x)) := by
  obtain ⟨A,hA,ha⟩ := normalized_potential_upper w₀ χ Ω h₀
  obtain ⟨B,_,hb⟩ := normalized_speed_upper h₀ Ω hχ
  obtain ⟨D,_,hd⟩ := normalized_log_lower h₀ Ω hχ ψ hψ hneg hs hε hbar
  let C := max A (max B D)
  have hAC : A ≤ C := le_max_left _ _
  have hBC : B ≤ C := (le_max_left B D).trans (le_max_right _ _)
  have hDC : D ≤ C := (le_max_right B D).trans (le_max_right _ _)
  have hC := hA.trans_le hAC
  refine ⟨C, hC, ?_⟩
  intro w φ h0 h
  have hw := (normalized_iff_potential (w := w) (w₀ := w₀) Ω hχ).mpr ⟨φ,h0,h⟩
  let U := {x : X // ψ x ≠ ⊥}
  let f (t : ℝ) (x : U) := φ t x.val
  let d (t : ℝ) (x : U) := kahlerLog (w t) Ω x.val - φ t x.val
  let b (x : U) := (ψ x.val).unbotD 0
  have hc (t : ℝ) (_ : 0 ≤ t) : Continuous (f t) :=
    (φ t).contMDiff.continuous.comp continuous_subtype_val
  have hder (T : ℝ) (hT : 0 < T) (t : ℝ) (ht : t ∈ Ico 0 T) (x : U) :
      HasDerivWithinAt (fun s ↦ f s x) (d t x) (Ico 0 T) t :=
    ((h T hT).2 t ht).2.2 x.val
  have hu (t : ℝ) (ht : 0 ≤ t) (x : U) : d t x ≤ C * (1+t) * Real.exp (-t) := by
    have hT := ht.trans_lt (lt_add_one t)
    have hmem : t ∈ Ico (0 : ℝ) (t+1) := ⟨ht,lt_add_one t⟩
    rw [← (hder _ hT t hmem x).derivWithin (uniqueDiffOn_Ico _ _ t hmem)]
    exact (hb w φ h0 h _ hT _ hmem x.val).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBC (add_nonneg zero_le_one ht)) (Real.exp_pos _).le)
  have hl (t : ℝ) (ht : 0 ≤ t) (x : U) : b x - C ≤ f t x + d t x := by
    have he := hd w hw t ht x.val
    rw [← WithBot.coe_unbot _ x.property, WithBot.coe_le_coe] at he
    unfold b f d
    rw [← WithBot.coe_unbot _ x.property, WithBot.unbotD_coe]
    linarith only [he,hDC]
  obtain ⟨L,hL,htend⟩ := normalized_potential_limit hC.le hc hder hu hl
  refine ⟨L,hL,?_⟩
  intro x
  obtain ⟨hlim,hlo,hup⟩ := htend x
  have hupper : L x ≤ C := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (ha w φ h0 h t ht x.val).trans hAC
  refine ⟨hlim,hlo,hupper,hup,?_⟩
  obtain ⟨seq,hseq,hsq,hzero⟩ := normalized_speed_zero_sequence
    (d := fun t ↦ d t x) (fun T hT t ht ↦ hder T hT t ht x) hlim
  refine ⟨seq,hseq,hsq,?_,?_⟩
  · apply hzero.congr
    intro k
    have hk : 0 < seq k := (Nat.cast_nonneg k).trans_lt (hseq k).1
    have hT := hk.trans (lt_add_one (seq k))
    exact ((hder _ hT _ ⟨hk.le,lt_add_one _⟩ x).hasDerivAt
      (Ico_mem_nhds hk (lt_add_one _))).deriv.symm
  · have hlog := hzero.add (hlim.comp hsq)
    rw [zero_add] at hlog
    exact hlog.congr fun k ↦ sub_add_cancel _ _

end KAWA
