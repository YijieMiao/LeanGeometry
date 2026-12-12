module

public import LeanWorkspace.KAWA.KahlerClass

/-! # The boundary of the disjointness assertion in §2.1 -/
public section
namespace KAWA
open scoped Pointwise

/-- A concrete connected compact complex zero-fold. This case matters only
when dimension zero is allowed in the quantifier in §2.1. -/
theorem zero_dimensional_witness :
    let K : Set (H11 0 (Fin 0 → ℂ)) := kahlerCone 0 (Fin 0 → ℂ)
    0 ∈ K ∩ (-K) := by
  have h := (zero_mem_kahlerCone_iff 0 (Fin 0 → ℂ)).mpr (Or.inr rfl)
  exact ⟨h, show -(0 : H11 0 (Fin 0 → ℂ)) ∈ kahlerCone 0 (Fin 0 → ℂ) by rwa [neg_zero]⟩

end KAWA
