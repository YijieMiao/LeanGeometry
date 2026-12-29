module

import EContinueStep
import Mathlib.Util.AssertNoSorry

/-! # Propagating a parameter condition and normalizing its corrected potential -/

namespace KAWA.Elliptic
open Set Filter
open scoped Topology Manifold ContDiff ComplexOrder

example (P : ℝ → Prop) (h₀ : P 0)
    (hc : IsClosed {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ P s})
    (ho : ∀ s ∈ Icc (0 : ℝ) 1, P s → ∀ᶠ r : ℝ in 𝓝 0, P (s + r)) :
    ∀ s ∈ Icc (0 : ℝ) 1, P s :=
  forall_Icc_of_closed_of_eventually P h₀ hc ho

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

example (hp : IsKahler p) (F : FunR) (x₀ : X)
    {s k : ℝ} (u : FunR) (hq : IsKahler (p + ddC n X u))
    (he : ∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (s * F x))
    (r c : ℝ) (v : FunR)
    (hv : ∀ j : Chart n X, ∀ z ∈ j.val.target,
      (metricMatrix (p + ddC n X u) j z + chartLevi v j z).PosDef ∧
      Real.log ((metricMatrix (p + ddC n X u) j z + chartLevi v j z).det.re /
        (metricMatrix (p + ddC n X u) j z).det.re) = r * F (j.val.symm z) - c) :
    ∃ w : FunR, w x₀ = 0 ∧ IsKahler (p + ddC n X w) ∧
      ∀ x, relativeDet hp (p + ddC n X w) x =
        k * Real.exp (-c) * Real.exp ((s + r) * F x) :=
  add_log_correction hp F x₀ u hq he r c v hv

assert_no_sorry KAWA.Elliptic.forall_Icc_of_closed_of_eventually
assert_no_sorry KAWA.Elliptic.add_log_correction
#print axioms KAWA.Elliptic.forall_Icc_of_closed_of_eventually
#print axioms KAWA.Elliptic.add_log_correction

end KAWA.Elliptic
