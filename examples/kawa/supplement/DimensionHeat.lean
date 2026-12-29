module

public import LeanGeometry.KahlerRicciFlow.FlowInterval
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Real heat coordinates and the zero-dimensional Kähler–Ricci flow

The Euclidean heat estimates require a nonempty coordinate index. When
the complex dimension is zero, the space of closed real (1,1)-forms is
itself trivial, so the flow equation holds on every positive time window.
-/

public section
namespace KAWA
open Set Filter
open scoped Manifold ContDiff Matrix.Norms.Elementwise

/-- A positive-dimensional complex chart has real Euclidean coordinates
with a nonempty finite ordinal as index set. -/
theorem exists_real_coordinates (n : ℕ) (hn : n ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ Nonempty (EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin n → ℂ)) := by
  let : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  exact ⟨Module.finrank ℝ (Fin n → ℂ), Module.finrank_pos,
    ⟨ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin⟩⟩

local notation "V" => (Fin 0 → ℂ)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 0 → ℂ) X]

private theorem closedForm_zero_dim (w : ↥(closedForms 0 X)) : w = 0 := by
  apply closedForm_ext
  intro e z hz
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0, v 1] := Subsingleton.elim _ _
  have hm : metricMatrix w e z = metricMatrix 0 e z := by
    ext i j
    exact Fin.elim0 i
  rw [hv, metricMatrix_eval w e hz, metricMatrix_eval 0 e hz, hm]

variable [IsManifold 𝓘(ℂ, V) ω X] [T2Space X] [CompactSpace X]

/-- In complex dimension zero the constant path solves (1.1) uniquely
on every half-open interval of positive length. -/
theorem exists_flow_zero_dim (g₀ : KahlerMetric 0 X) (T : ℝ) (hT : 0 < T) :
    ∃! w, SolvesKRF hT g₀ w := by
  refine ⟨fun _ ↦ g₀, ⟨fun _ ↦ g₀.val, fun _ _ ↦ rfl, ?_, rfl,
    fun _ _ ↦ g₀.property, ?_⟩, ?_⟩
  · intro e t z _ hz
    exact ⟨fun p ↦ metricMatrix g₀.val e p.2,
      (metricMatrix_smooth g₀.val e hz).comp (f := Prod.snd) (t,z) contDiffAt_snd,
      EventuallyEq.rfl⟩
  · intro t ht e z _
    rw [closedForm_zero_dim (ricciForm g₀.val g₀.property)]
    change HasDerivWithinAt (fun _ ↦ g₀.val.val e z) (-0) _ _
    rw [neg_zero]
    exact hasDerivWithinAt_const _ _ _
  · intro w _
    funext t
    apply Subtype.ext
    exact (closedForm_zero_dim (w t).val).trans (closedForm_zero_dim g₀.val).symm

end KAWA
