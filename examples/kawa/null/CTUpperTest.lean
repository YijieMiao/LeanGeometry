module

public import LeanGeometry.KahlerRicciFlow.SpeedBarrier
public import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Module
public import LeanGeometry.Analysis.PDE.SingularNormalization

/-! # Smooth upper tests and the Richberg perturbation on compact Kähler manifolds -/

public section
noncomputable section
namespace KAWA.CT
open Set Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ} {a : H11 n X}
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open scoped MatrixOrder ComplexOrder
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- The viscosity inequality at one point, tested by smooth functions
touching from above. This is not a definition of a positive current. -/
@[expose] def UpperLeviAt (b p : ↥(closedForms n X)) (c : ℝ) (u : X → WithBot ℝ) (x : X) : Prop :=
  ∀ f : FunR, u x = ↑(f x) → (∀ᶠ y in 𝓝 x, u y ≤ ↑(f y)) →
    ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z = x →
    c • metricMatrix b e z ≤ metricMatrix (p + ddC n X f) e z

variable {c : ℝ} {u v : X → WithBot ℝ} {x : X}

omit [CompactSpace X] [T2Space X] in
/-- Use one active branch of an upper envelope, even when it is tied. -/
theorem UpperLeviAt.envelope (h : UpperLeviAt b p c u x)
    (he : u x = v x) (hle : ∀ᶠ y in 𝓝 x, u y ≤ v y) : UpperLeviAt b p c v x := by
  intro f hf hloc
  apply h f (he.trans hf)
  filter_upwards [hle,hloc] with y hy hfy using hy.trans hfy

/-- Cost of subtracting a smooth cutoff. The sign of the perturbation
is tracked by the actual form, so a separate norm bound is unnecessary. -/
theorem UpperLeviAt.shift (h : UpperLeviAt b p (2*c) u x) (g : FunR)
    (hg : IsKahler (c • b + ddC n X g)) :
    UpperLeviAt b p c (fun y ↦ u y + ↑(g y)) x := by
  intro f hf hloc e z hz he
  have heq : u x = ↑((f - g) x) := by
    change u x = ↑(f x - g x)
    rw [sub_eq_add_neg, WithBot.coe_add, ← hf, add_assoc, ← WithBot.coe_add,
      add_neg_cancel, WithBot.coe_zero, add_zero]
  have hle : ∀ᶠ y in 𝓝 x, u y ≤ ↑((f - g) y) := by
    filter_upwards [hloc] with y hy
    change u y ≤ ↑(f y - g y)
    rw [sub_eq_add_neg, WithBot.coe_add]
    have hh := add_le_add_left hy (↑(-g y) : WithBot ℝ)
    simpa only [add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, add_zero] using hh
  have hi := add_le_add (h _ heq hle e z hz he) (metricMatrix_posDef hg e hz).posSemidef.nonneg
  rw [add_zero, ← metricMatrix_add, map_sub,
    show p + (ddC n X f - ddC n X g) + (c • b + ddC n X g) =
      (p + ddC n X f) + c • b by abel, metricMatrix_add _ (c • b),
    metricMatrix_smul, two_mul, add_smul] at hi
  exact le_of_add_le_add_right hi

/-- A separate sufficiently small decrease per chart is enough for
a common positive lower bound. No dependence on the point of contact. -/
theorem richberg_cutoff (hb : IsKahler b) (hc : 0 < c)
    {K U : Set X} (hk : IsClosed K) (ho : IsOpen U) (hku : K ⊆ U) :
    ∃ g : FunR, (∀ x, g x ≤ 0) ∧ (∀ x ∈ K, g x = 0) ∧ (∀ x ∉ U, g x < 0) ∧
      IsKahler (c • b + ddC n X g) := by
  let : IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ X := real_smooth_manifold
  obtain ⟨θ,hθ,h1,hbnd⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (n := ⊤) 𝓘(ℝ, Fin n → ℂ) hk ho.isClosed_compl (disjoint_compl_right.mono_left hku)
  obtain ⟨r,hr,h⟩ := negative_background_time (hb.smul hc) (ddC n X θ)
  refine ⟨r • θ,fun x ↦ mul_nonpos_of_nonpos_of_nonneg hr.le (hbnd x).1,?_,?_,by rwa [map_smul]⟩
  · intro x hx
    change r * θ x = 0
    rw [show θ x = 0 from hθ hx,mul_zero]
  · intro x hx
    change r * θ x < 0
    rwa [show θ x = 1 from h1 hx,mul_one]

end KAWA.CT
