import UniPlane
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The periods of a compact torus form a full lattice

The quotient by the real span is a compact normed real vector space.
Hence it vanishes. Discreteness then gives an integral rank of two.
-/

noncomputable section
namespace KAWA.Uni
open Set
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable (Λ : AddSubgroup ℂ) [CompactSpace (ℂ ⧸ Λ)]

theorem torus_span_top : Submodule.span ℝ (Λ : Set ℂ) = ⊤ := by
  let S := Submodule.span ℝ (Λ : Set ℂ)
  let : IsClosed (S : Set ℂ) := S.isClosed_of_finiteDimensional
  let f : (ℂ ⧸ Λ) →+ (ℂ ⧸ S) := QuotientAddGroup.lift Λ S.mkQ.toAddMonoidHom (by
    intro z hz
    exact (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span hz))
  have hf : Continuous f :=
    (QuotientAddGroup.isQuotientMap_mk Λ).continuous_iff.mpr
      S.mkQ.continuous_of_finiteDimensional
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨z,rfl⟩ := S.mkQ_surjective x
    exact ⟨QuotientAddGroup.mk z,rfl⟩
  have hc := hs.compactSpace hf
  apply top_unique
  intro z _
  apply (Submodule.Quotient.mk_eq_zero S).mp
  by_contra hn
  let : Nontrivial (ℂ ⧸ S) := ⟨_,_,hn⟩
  exact not_compactSpace_iff.mpr (inferInstance : NoncompactSpace (ℂ ⧸ S)) hc

variable [DiscreteTopology Λ]

/-- The two presentations of the period subgroup carry the same topology. -/
scoped instance torus_int_discrete (L : AddSubgroup ℂ) [DiscreteTopology L] :
    DiscreteTopology L.toIntSubmodule :=
  inferInstanceAs (DiscreteTopology L)

theorem isZLattice_of_torus_compact : IsZLattice ℝ Λ.toIntSubmodule := by
  exact ⟨torus_span_top Λ⟩

theorem torus_finrank : Module.finrank ℤ Λ.toIntSubmodule = 2 := by
  let := isZLattice_of_torus_compact Λ
  exact (ZLattice.rank ℝ Λ.toIntSubmodule).trans Complex.finrank_real_complex

end KAWA.Uni
