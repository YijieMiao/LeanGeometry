module

import SubcriticalTerminal
import Mathlib.Util.AssertNoSorry

/-! # Clients for smooth limits along arbitrary subcritical flows -/

noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b χ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1024

assert_no_sorry subcritical_terminal
#print axioms subcritical_terminal

example (hb : IsKahler b) (hT : 0 < T) {S : ℝ} (hTS : T < S)
    (hB : ∀ t ∈ Icc 0 S, IsKahler (b + t • χ)) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (hw : IsKahlerRicciFlow b w T) :
    let φ := flowPotential hw.1 hw.2.2.choose Ω
    ∃! f : FunR, IsKahler (b + T • χ + ddC n X f) ∧
      TendstoUniformly (fun s ↦ ⇑(φ s)) (⇑f) (𝓝[<] T) ∧
      (∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
        TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m (φ t ∘ e.val.symm))
          (iteratedFDeriv ℝ m (f ∘ e.val.symm)) (𝓝[<] T) K) ∧
      (∀ k, Tendsto (fun t ↦ scalarCKNorm b (φ t - f) k) (𝓝[<] T) (𝓝 0)) :=
  subcritical_terminal hb hT hTS hB Ω hχ hw

example (hb : IsKahler b) (hT : 0 < T) {S : ℝ} (hTS : T < S)
    (hB : ∀ t ∈ Icc 0 S, IsKahler (b + t • χ)) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (hw : IsKahlerRicciFlow b w T) :
    ∃ f : FunR, IsKahler (b + T • χ + ddC n X f) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        Tendsto (fun t ↦ (w t).val e z) (𝓝[<] T) (𝓝 ((b + T • χ + ddC n X f).val e z)) := by
  obtain ⟨f,⟨hf,_,hjets,_⟩,_⟩ := subcritical_terminal hb hT hTS hB Ω hχ hw
  refine ⟨f,hf,terminal_form_limit hw hT Ω hχ f ?_⟩
  exact fun e z hz ↦
    (hjets e 2 {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at (mem_singleton z)

end KAWA
