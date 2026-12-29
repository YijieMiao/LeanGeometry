module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Sequences

/-! # Uniform subsequences for bounded equicontinuous scalar potentials -/

public section
namespace KAWA.Yau
open Filter Set BoundedContinuousFunction

/-- Arzelà–Ascoli for a sequence of unbundled real functions on a compact
space. No countability or metrizability assumption on the source is needed. -/
theorem subseq_of_equicontinuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (u : ℕ → X → ℝ) (hc : ∀ i, Continuous (u i)) (he : Equicontinuous u)
    (C : ℝ) (hb : ∀ i x, |u i x| ≤ C) :
    ∃ (f : X → ℝ) (φ : ℕ → ℕ), Continuous f ∧ StrictMono φ ∧
      TendstoUniformly (fun i ↦ u (φ i)) f atTop := by
  let U : ℕ → X →ᵇ ℝ := fun i ↦ mkOfCompact ⟨u i,hc i⟩
  have hK : IsCompact (closure (range U)) := by
    apply arzela_ascoli (Icc (-C) C) isCompact_Icc
    · rintro _ x ⟨i,rfl⟩
      exact abs_le.mp (hb i x)
    · let j : range U → ℕ := fun g ↦ g.property.choose
      have hj : ((↑) : range U → X → ℝ) = u ∘ j := by
        funext g x
        exact (congrArg (fun f : X →ᵇ ℝ ↦ f x) g.property.choose_spec).symm
      rw [hj]
      exact he.comp j
  obtain ⟨f,_,φ,hφ,hf⟩ := hK.tendsto_subseq (x := U)
    (fun i ↦ subset_closure (mem_range_self i))
  exact ⟨⇑f,φ,f.continuous,hφ,tendsto_iff_tendstoUniformly.mp hf⟩

end KAWA.Yau
