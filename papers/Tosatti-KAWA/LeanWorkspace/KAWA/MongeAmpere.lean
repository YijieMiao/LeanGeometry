module

public import LeanWorkspace.KAWA.FlowEquation
public import LeanWorkspace.KAWA.TimePrimitive

/-! # KAWA Lemma 3.3 in the log determinant presentation -/

public section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
variable [IsManifold 𝓘(ℂ, V(n)) ω X]
variable [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯
variable {T : ℝ} {w : ℝ → ↥(closedForms n X)} {w₀ χ : ↥(closedForms n X)}


section Potential
variable (hw : SmoothMetricFamily w T) (hp : ∀ t ∈ Ico 0 T, IsKahler (w t))
    (Ω : PositiveVolume n X)

theorem flowPotential_smooth :
    SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ flowPotential hw hp Ω p.2 p.1) T := by
  have hs : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ kahlerLog (w p.2) Ω p.1) T :=
    fun e ↦ hw.locallySmooth_kahlerLog hp Ω e
  intro e t z ht hz
  obtain ⟨G, hG, he⟩ := hs.timePrimitive e t z ht hz
  refine ⟨G, hG, ?_⟩
  filter_upwards [self_mem_nhdsWithin, he] with p h h'
  rw [flowPotential_apply hw hp Ω h.1]
  exact h'

theorem flowPotential_continuous :
    ContinuousOn (fun p : X × ℝ ↦ flowPotential hw hp Ω p.2 p.1) (univ ×ˢ Ico 0 T) :=
  (continuousOn_timePrimitive (hw.continuousOn_kahlerLog hp Ω)).congr
    (fun _ h ↦ flowPotential_apply hw hp Ω h.2 _)

theorem flowPotential_deriv {t : ℝ} (ht : t ∈ Ico 0 T) (x : X) :
    HasDerivWithinAt (fun s ↦ flowPotential hw hp Ω s x)
      (kahlerLog (w t) Ω x) (Ico 0 T) t :=
  (hasDerivWithinAt_timePrimitive (hw.continuousOn_kahlerLog hp Ω) t ht x).congr
    (fun _ h ↦ flowPotential_apply hw hp Ω h x) (flowPotential_apply hw hp Ω ht x)

/-- No uniqueness for the flow is used. Scalar integration alone fixes the potential
once its time derivative and its initial value are specified. -/
theorem flowPotential_eq_of_deriv {φ : ℝ → FunR} (h0 : φ 0 = 0)
    (hd : ∀ t ∈ Ico 0 T, ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
      (kahlerLog (w t) Ω x) (Ico 0 T) t) {t : ℝ} (ht : t ∈ Ico 0 T) :
    φ t = flowPotential hw hp Ω t := by
  ext x
  have hc : Continuous (fun s : ℝ ↦ (x, s)) := continuous_const.prodMk continuous_id
  have hg := (hw.continuousOn_kahlerLog hp Ω).comp hc.continuousOn
    (s := Ico 0 T) (fun _ h ↦ ⟨mem_univ x, h⟩)
  have hi := (hasDerivWithinAt_ico_iff (fun s ↦ φ s x)
    (fun s ↦ kahlerLog (w s) Ω x) hg).mp (fun s hs ↦ hd s hs x) t ht
  rw [h0] at hi
  change φ t x - 0 = _ at hi
  rw [sub_zero] at hi
  exact hi.trans (flowPotential_apply hw hp Ω ht x).symm

end Potential

/-- Both directions of Lemma 3.3. The hypothesis on the fixed reference
density is exactly equation (3.4). Only the perturbed form must be positive. -/
theorem kahlerRicciFlow_iff_potential (hw : SmoothMetricFamily w T) (hp : ∀ t ∈ Ico 0 T, IsKahler (w t))
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) (hT : 0 < T) :
    IsKahlerRicciFlow w₀ w T ↔
      ∃ φ : ℝ → FunR, SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        φ 0 = 0 ∧ ∀ t ∈ Ico 0 T,
          w t = w₀ + t • χ + ddC n X (φ t) ∧
          IsKahler (w₀ + t • χ + ddC n X (φ t)) ∧
          ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w₀ + t • χ + ddC n X (φ t)) Ω x) (Ico 0 T) t := by
  have h := flow_equation_iff_integral (w₀ := w₀) hw hp Ω hχ hT
  constructor
  · rintro ⟨_, h0, _, hd⟩
    have he := h.mp ⟨h0, hd⟩
    refine ⟨flowPotential hw hp Ω, flowPotential_smooth hw hp Ω,
      flowPotential_zero hw hp Ω hT, ?_⟩
    intro t ht
    refine ⟨he t ht, ?_, ?_⟩
    · rw [← he t ht]
      exact hp t ht
    · rw [← he t ht]
      exact flowPotential_deriv hw hp Ω ht
  · rintro ⟨φ, _, h0, hφ⟩
    have hd : ∀ t ∈ Ico 0 T, ∀ x, HasDerivWithinAt (fun s ↦ φ s x)
        (kahlerLog (w t) Ω x) (Ico 0 T) t := by
      intro t ht
      rw [(hφ t ht).1]
      exact (hφ t ht).2.2
    obtain ⟨hi, he⟩ := h.mpr (by
      intro t ht
      rw [← flowPotential_eq_of_deriv hw hp Ω h0 hd ht]
      exact (hφ t ht).1)
    exact ⟨hw, hi, hp, he⟩

end KAWA
