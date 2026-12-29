module

public import CutoffError
import Mathlib.Util.AssertNoSorry

/-!
# Independent clients of the short-time estimate

Separate the value and gradient estimates and instantiate the local
theorem on the half-radius ball. The input norm controls the forcing
only up to the final time used for the localized equation.
-/

namespace KAWA.CutoffClient
open Set Filter KAWA.Cutoff
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal ENNReal Topology

variable {E Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {a T t R r M C : ℝ≥0}

example (ha : a < 1) : Tendsto (gain a) (𝓝 (0 : ℝ≥0)) (𝓝 0) :=
  gain_tendsto ha

example (ha : a < 1) (hr : r < R) (hT : 0 < T)
    (x : E) (K B ε : ℝ≥0) (he : 0 < ε) :
    ∃ τ : ℝ≥0, 0 < τ ∧ τ ≤ T ∧ ∀ d ≤ τ, ∀ L : ℝ≥0, ∀ w : ℝ → E → Y,
      w 0 = 0 → IsParabolicC2On (cylinder x R T) w →
      eParabolicC2HolderGaugeOn a (cylinder x R T) w ≤ ↑(K * L) →
      Controlled a (ε * L) (cylinder x r d) (lower w) ∧
      ∀ B' : ParabolicPoint E → (Y × (E →L[ℝ] Y)) →L[ℝ] Z,
        Controlled a B (cylinder x r d) B' →
        Controlled a (ε * L) (cylinder x r d) (fun p => B' p (lower w p)) :=
  exists_cutoff_time ha hr hT x K B ε he

/-- Both separate bounds are controlled by the same factor, which vanishes
for every exponent strictly below one as the end time decreases to zero. -/
public theorem value_gradient (x : E) (v : ℝ → E → Y)
    (ha : a < 1) (hr : r < R) (ht : t ≤ T)
    (h0 : v 0 = 0) (hv : IsParabolicC2On (cylinder x R T) v)
    (hg : eParabolicC2HolderGaugeOn a (cylinder x R T) v ≤ ↑(M*C)) :
    let K := gain a t * ((5 + 2 / (R-r)) * M) * C
    (∀ p ∈ cylinder x r t, ‖v p.time p.space‖ ≤ K ∧
      ‖fderiv ℝ (v p.time) p.space‖ ≤ K) ∧
    HolderWith K a ((cylinder x r t).domRestrict fun p => v p.time p.space) ∧
    HolderWith K a ((cylinder x r t).domRestrict fun p => fderiv ℝ (v p.time) p.space) := by
  obtain ⟨hn, hh⟩ := lower_control ha.le hr ht h0 hv hg
  refine ⟨fun p hp => max_le_iff.mp (hn p hp), ?_, ?_⟩
  · intro p q
    exact le_trans (le_max_left _ _) (hh p q)
  · intro p q
    exact le_trans (le_max_right _ _) (hh p q)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "X" => EuclideanSpace ℝ ι

example [CompleteSpace Y] (x : X) (A : ℝ → X → Matrix ι ι ℝ) (hp : (A 0 x).PosDef)
    (ha : 0 < a) (ha' : a < 1) (hR : 0 < R)
    (hh : ∀ i j, HolderWith M a ((cylinder x R (R^2)).domRestrict
      fun p => A p.time p.space i j)) :
    ∃ s : ℝ≥0, 0 < s ∧ s ≤ R ∧ ∃ K : ℝ≥0, ∀ ρ < s, ∀ B ε : ℝ≥0, 0 < ε →
      ∃ τ : ℝ≥0, 0 < τ ∧ τ ≤ s^2 ∧ ∀ d ≤ τ, ∀ L : ℝ≥0, ∀ g : ℝ → X → Y,
      Controlled a L (cylinder x s d) (fun p => g p.time p.space) →
      ∃ v : ℝ → X → Y, v 0 = 0 ∧ IsParabolicC2On (cylinder x s d) v ∧
        (∀ p ∈ cylinder x s d, HasDerivAt (fun z => v z p.space)
          (matrixLap (A p.time p.space) (fderiv ℝ (fderiv ℝ (v p.time)) p.space)
            + g p.time p.space) p.time) ∧
        eParabolicC2HolderGaugeOn a (cylinder x s d) v ≤ ↑(K*L) ∧
        Controlled a (ε * L) (cylinder x ρ d) (lower v) ∧
        ∀ b : ParabolicPoint X → (Y × (X →L[ℝ] Y)) →L[ℝ] Z,
          Controlled a B (cylinder x ρ d) b →
          Controlled a (ε * L) (cylinder x ρ d) (fun p => b p (lower v p)) :=
  exists_local_solution_with_cutoff_control x A hp ha ha' hR hh

example (x : X) (A : ℝ → X → Matrix ι ι ℝ) (hp : (A 0 x).PosDef)
    (ha : 0 < a) (ha' : a < 1) (hR : 0 < R)
    (hh : ∀ i j, HolderWith M a ((cylinder x R (R^2)).domRestrict
      fun p => A p.time p.space i j)) :
    ∃ s : ℝ≥0, 0 < s ∧ s ≤ R ∧ ∃ K : ℝ≥0, ∀ ρ < s, ∀ χ : X → ℝ,
      ContDiff ℝ 3 χ → ∀ ε : ℝ≥0, 0 < ε →
      ∃ τ : ℝ≥0, 0 < τ ∧ τ ≤ s^2 ∧ ∀ d ≤ τ, ∀ L : ℝ≥0, ∀ g : ℝ → X → ℝ,
      Controlled a L (cylinder x s d) (fun p => g p.time p.space) →
      ∃ v : ℝ → X → ℝ, v 0 = 0 ∧ IsParabolicC2On (cylinder x s d) v ∧
        (∀ p ∈ cylinder x s d, HasDerivAt (fun z => v z p.space)
          (matrixLap (A p.time p.space) (fderiv ℝ (fderiv ℝ (v p.time)) p.space)
            + g p.time p.space) p.time) ∧
        eParabolicC2HolderGaugeOn a (cylinder x s d) v ≤ ↑(K*L) ∧
        Controlled a (ε * L) (cylinder x ρ d) (lower v) ∧
        Controlled a (ε * L) (cylinder x ρ d) (fun p =>
          χ p.space * g p.time p.space -
            (deriv (fun z => χ p.space * v z p.space) p.time -
             matrixLap (A p.time p.space) (fderiv ℝ (fderiv ℝ (χ * v p.time)) p.space))) :=
  exists_local_solution_with_small_error x A hp ha ha' hR hh

/-- The scalar equation on a half-radius cylinder. A single time and
constant serve all sources on the chosen short slab. -/
public theorem half_radius (x : X) (A : ℝ → X → Matrix ι ι ℝ) (hp : (A 0 x).PosDef)
    (ha : 0 < a) (ha' : a < 1) (hR : 0 < R)
    (hh : ∀ i j, HolderWith M a ((cylinder x R (R^2)).domRestrict
      fun p => A p.time p.space i j)) :
    ∃ s : ℝ≥0, 0 < s ∧ s ≤ R ∧ ∃ K : ℝ≥0, ∀ χ : X → ℝ,
      ContDiff ℝ 3 χ → ∀ ε : ℝ≥0, 0 < ε →
      ∃ τ : ℝ≥0, 0 < τ ∧ τ ≤ s^2 ∧ ∀ L : ℝ≥0, ∀ g : ℝ → X → ℝ,
      (∀ p ∈ cylinder x s τ, ‖g p.time p.space‖ ≤ L) →
      HolderWith L a ((cylinder x s τ).domRestrict fun p => g p.time p.space) →
      ∃ v : ℝ → X → ℝ, v 0 = 0 ∧ IsParabolicC2On (cylinder x s τ) v ∧
        (∀ p ∈ cylinder x s τ, derivWithin (fun z => v z p.space)
          (Icc 0 (τ : ℝ)) p.time - matrixLap (A p.time p.space)
            (fderiv ℝ (fderiv ℝ (v p.time)) p.space) = g p.time p.space) ∧
        eParabolicC2HolderGaugeOn a (cylinder x s τ) v ≤ ↑(K*L) ∧
        Controlled a (ε * L) (cylinder x (s/2) τ) (lower v) ∧
        Controlled a (ε * L) (cylinder x (s/2) τ) (fun p =>
          χ p.space * g p.time p.space -
            (deriv (fun z => χ p.space * v z p.space) p.time -
             matrixLap (A p.time p.space) (fderiv ℝ (fderiv ℝ (χ * v p.time)) p.space))) := by
  obtain ⟨s, hs, hsR, K, solve⟩ := exists_local_solution_with_small_error x A hp ha ha' hR hh
  refine ⟨s, hs, hsR, K, ?_⟩
  intro χ hc ε he
  obtain ⟨τ, hτ, hτ', short⟩ := solve _ (half_lt_self hs) χ hc ε he
  refine ⟨τ, hτ, hτ', ?_⟩
  intro L g hn hg
  obtain ⟨v, hz, hu, hpde, hv, hlo, hres⟩ := short τ le_rfl L g ⟨hn, hg⟩
  refine ⟨v, hz, hu, ?_, hv, hlo, hres⟩
  intro p h
  have ht : 0 < (τ : ℝ) := by exact_mod_cast hτ
  rw [(hpde p h).hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Icc ht).uniqueDiffWithinAt h.1)]
  exact add_sub_cancel_left _ _

end KAWA.CutoffClient

assert_no_sorry KAWA.Cutoff.lower
#print axioms KAWA.Cutoff.lower
assert_no_sorry KAWA.Cutoff.cylinder
#print axioms KAWA.Cutoff.cylinder
assert_no_sorry KAWA.Cutoff.Controlled
#print axioms KAWA.Cutoff.Controlled
assert_no_sorry KAWA.Cutoff.gain
#print axioms KAWA.Cutoff.gain
assert_no_sorry KAWA.Cutoff.gain_tendsto
#print axioms KAWA.Cutoff.gain_tendsto
assert_no_sorry KAWA.Cutoff.cylinder_mono
#print axioms KAWA.Cutoff.cylinder_mono
assert_no_sorry KAWA.Cutoff.Controlled.mono
#print axioms KAWA.Cutoff.Controlled.mono
assert_no_sorry KAWA.Cutoff.Controlled.apply
#print axioms KAWA.Cutoff.Controlled.apply
assert_no_sorry KAWA.Cutoff.lower_control
#print axioms KAWA.Cutoff.lower_control
assert_no_sorry KAWA.Cutoff.exists_cutoff_time
#print axioms KAWA.Cutoff.exists_cutoff_time
assert_no_sorry KAWA.Cutoff.exists_local_solution_with_cutoff_control
#print axioms KAWA.Cutoff.exists_local_solution_with_cutoff_control
assert_no_sorry KAWA.Cutoff.cutoffCoefficient
#print axioms KAWA.Cutoff.cutoffCoefficient
assert_no_sorry KAWA.Cutoff.cutoff_identity
#print axioms KAWA.Cutoff.cutoff_identity
assert_no_sorry KAWA.Cutoff.exists_cutoff_coefficient_bound
#print axioms KAWA.Cutoff.exists_cutoff_coefficient_bound
assert_no_sorry KAWA.Cutoff.exists_local_solution_with_small_error
#print axioms KAWA.Cutoff.exists_local_solution_with_small_error
assert_no_sorry KAWA.CutoffClient.value_gradient
#print axioms KAWA.CutoffClient.value_gradient
assert_no_sorry KAWA.CutoffClient.half_radius
#print axioms KAWA.CutoffClient.half_radius
