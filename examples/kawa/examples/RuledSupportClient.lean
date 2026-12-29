module

import RuledSupport
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped Topology
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

assert_no_sorry KAWA.Ruled.localized_away
#print axioms KAWA.Ruled.localized_away
assert_no_sorry KAWA.Ruled.formSupport
#print axioms KAWA.Ruled.formSupport
assert_no_sorry KAWA.Ruled.supported_representative
#print axioms KAWA.Ruled.supported_representative

example (K : Set Surface) (hK : IsCompact K) (hd : Disjoint K (range hyperplane)) :
    ∃ p : ↥(closedForms 2 Surface), classOf 2 Surface p = a ∧
      ∃ N : Set Surface, IsOpen N ∧ K ⊆ N ∧
        ∀ (e : Chart 2 Surface) z, e.val.symm z ∈ N → p.val e z = 0 :=
  localized_away K hK hd

example (U : Set Surface) (hu : IsOpen U) (hH : range hyperplane ⊆ U) :
    ∃ p : ↥(closedForms 2 Surface),
      classOf 2 Surface p = (2 * Real.pi)⁻¹ • classOf 2 Surface ambientForm ∧
      closure {x | ∃ e : Chart 2 Surface, x ∈ e.val.source ∧ p.val e (e.val x) ≠ 0} ⊆ U ∧
      Disjoint (formSupport p) (range exceptional) ∧
      ∀ (e : Chart 2 Surface) z, e.val.symm z ∈ range exceptional → p.val e z = 0 :=
  supported_representative U hu hH

example : ∃ p : ↥(closedForms 2 Surface), classOf 2 Surface p = a ∧
    ∀ (e : Chart 2 Surface) (z : V), e.val.symm z ∈ range exceptional →
      ∀ᶠ y in 𝓝 z, p.val e y = 0 := by
  obtain ⟨p,hp,N,hN,hE,hzero⟩ := localized_away (range exceptional)
    embedding_exceptional.isClosed_range.isCompact disjoint_sections
  refine ⟨p,hp,?_⟩
  intro e z hz
  have ht : z ∈ e.val.target := by rw [target_eq]; trivial
  exact ((e.val.continuousAt_symm ht).tendsto.eventually
    (hN.eventually_mem (hE hz))).mono (fun y hy ↦ hzero e y hy)

end KAWA.Ruled
