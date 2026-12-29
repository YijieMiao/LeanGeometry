module

public import RuledAtlas

/-!
# The fiber index is intrinsic to an affine chart

A patch contains the point of the exceptional divisor in direction [1:1]
precisely when its fiber coordinate is finite.
-/

public section
noncomputable section
namespace KAWA.Ruled
open Set Projectivization
open scoped LinearAlgebra.Projectivization Topology Manifold ContDiff
local notation "V" => (Fin 2 → ℂ)
local notation "W" => (Fin 3 → ℂ)
local notation "Q" => ℙ ℂ (Fin 2 → ℂ)
local notation "R" => ℙ ℂ (Fin 3 → ℂ)

@[expose] def fiberIndex (e : Chart 2 Surface) : Bool := by
  classical
  exact if param false false ![1,0] ∈ e.val.source then false else true

@[simp] theorem fiberIndex_chart (i j : Bool) : fiberIndex (chart i j) = j := by
  classical
  unfold fiberIndex
  change (if param false false ![1,0] ∈ patch i j then false else true) = j
  rw [patch_iff]
  cases i <;> cases j <;> simp [direction,baseSlot,point,slot]

end KAWA.Ruled
