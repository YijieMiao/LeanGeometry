module

public import MTracePotential
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Representing a smooth germ by a global scalar test -/

public section
namespace KAWA.Mass
open Set Filter
open scoped Topology Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- A function smooth on an open set agrees near each point of that
set with a global smooth test. Its values outside the set are arbitrary. -/
theorem exists_smooth_germ (ψ : X → ℝ) {s : Set X} (hs : IsOpen s)
    (hψ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ ψ s) (x : X) (hx : x ∈ s) :
    ∃ g : FunR, ψ =ᶠ[𝓝 x] g := by
  let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
  have hd : Disjoint sᶜ ({x} : Set X) := disjoint_compl_left_iff_subset.mpr
    (singleton_subset_iff.mpr hx)
  obtain ⟨χ, hzero, hone, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (n := ⊤) 𝓘(ℝ, V) hs.isClosed_compl isClosed_singleton hd
  refine ⟨⟨fun y => χ y * ψ y, ?_⟩, ?_⟩
  · intro y
    by_cases hy : y ∈ s
    · exact (χ.contMDiff y).mul (hψ.contMDiffAt (hs.mem_nhds hy))
    · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hzero.filter_mono (nhds_le_nhdsSet (show y ∈ sᶜ from hy))] with z hz
      exact (congrArg (· * ψ z) hz).trans (zero_mul _)
  · filter_upwards [hone.filter_mono (nhds_le_nhdsSet (mem_singleton x))] with y hy
    change ψ y = χ y * ψ y
    rw [hy, one_mul]

end KAWA.Mass
