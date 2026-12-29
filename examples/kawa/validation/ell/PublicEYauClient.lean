module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # Public uses of the smooth volume equation and the strict ratio -/

section
noncomputable section
namespace KAWA.Elliptic
open KAWA.Yau
open KAWA.Mass
open MeasureTheory DifferentialGeometry Filter Set Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

open scoped Distributions
variable [NeZero n] [ConnectedSpace X]

-- A volume reference may be unrelated to the prescribed cohomology class.
example (hp : IsKahler p) :
    ∀ b : ↥(closedForms n X), IsKahler b → ∀ f : FunR, (∀ x, 0 < f x) →
      ∃ (β : ↥(closedForms n X)) (k : ℝ), IsKahler β ∧
        classOf n X β = classOf n X b ∧ 0 < k ∧ ∀ x, relativeDet hp β x = k * f x :=
  KAWA.Elliptic.prescribed_volume hp

example (hp : IsKahler p) :
    ∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (h : FunR),
      (∫ x, (Real.exp (h x) - 1) ∂μ(hb)) = 0 →
      ∃! φ : FunR, sSup (Set.range ⇑φ) = 0 ∧ IsKahler (b + ddC n X φ) ∧
        ∀ x, relativeDet hb (b + ddC n X φ) x = Real.exp (h x) :=
  KAWA.Elliptic.normalized_volume hp

-- Use the prescribed-volume solver directly at the original mass interface.
example (hp : IsKahler p) (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α) :
    let m := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let c := topPowerIntegral hp α / ((n : ℝ) * m)
    0 < m ∧ 0 < c ∧ HasLocalRealization hp α c :=
  KAWA.Mass.ratio_realization hp ha hv (KAWA.Elliptic.prescribed_volume hp)

-- A normalized solution solves the pointwise log equation in the original class.
example (hp : IsKahler p) (h : FunR) (hm : (∫ x, (Real.exp (h x) - 1) ∂μ(hp)) = 0) :
    ∃ φ : FunR, sSup (Set.range ⇑φ) = 0 ∧ IsKahler (p + ddC n X φ) ∧
      classOf n X (p + ddC n X φ) = classOf n X p ∧
      ∀ x, Real.log (relativeDet hp (p + ddC n X φ) x) = h x := by
  obtain ⟨φ,⟨hφ,hk,he⟩,_⟩ := KAWA.Elliptic.normalized_volume hp p hp h hm
  exact ⟨φ,hφ,hk,(class_eq_iff n X _ _).mpr ⟨φ,rfl⟩,fun x ↦ by rw [he,Real.log_exp]⟩

variable (hp : IsKahler p) (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
include ha hv

example :
    let m := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let c := topPowerIntegral hp α / ((n : ℝ) * m)
    0 < m ∧ 0 < c ∧ HasLocalRealization hp α c :=
  KAWA.Elliptic.ratio_realization hp ha hv

example :
    let m := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let c := topPowerIntegral hp α / ((n : ℝ) * m)
    0 < m ∧ 0 < c ∧ HasGlobalPotential hp α c :=
  KAWA.Elliptic.ratio_potential hp ha hv

example :
    let m := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let c := topPowerIntegral hp α / ((n : ℝ) * m)
    0 < m ∧ 0 < c ∧ ∃ ψ : X → WithBot ℝ, RepresentsCurrent hp α c ψ ∧
      ∃ (u : ℝ → FunR)
        (R : ∀ a : X, LocalRegularization.PositiveCurrent (domain (achart V a)) (imag n)),
        (∀ s > 0, classOf n X (α + ddC n X (u s)) = classOf n X α) ∧
        (∀ s > 0, ∀ x, (n : ℝ) * c ≤ metricTrace hp (α + ddC n X (u s)) x) ∧
        (∀ s > 0, (∫ x, u s x ∂μ(hp)) = ∫ x, (ψ x).unbotD 0 ∂μ(hp)) ∧
        (∀ g : FunR, Tendsto (fun s ↦ ∫ x, g x * u s x ∂μ(hp)) (𝓝[>] 0)
          (𝓝 (∫ x, g x * (ψ x).unbotD 0 ∂μ(hp)))) ∧
        (∀ a, (R a).IsClosed) ∧
        (∀ (a : X) (η : 𝓓(domain (achart V a), ℝ)) (v w : V),
          (R a).act η ![v,w] = (∫ z, η z * α.val (achart V a) z ![v,w] ∂coordHaar n) +
            ∫ x, pushTest hp (achart V a) (leviTest η v w) x * (ψ x).unbotD 0 ∂μ(hp)) ∧
        (∀ (a : X) (η : 𝓓(domain (achart V a), ℝ)), (∀ z, 0 ≤ η z) → ∀ v : V,
          c * (∫ z, η z * p.val (achart V a) z ![v, Complex.I • v] ∂coordHaar n) ≤
            (R a).act η ![v, Complex.I • v]) ∧
        ∀ (a : X) (η : 𝓓(domain (achart V a), ℝ)) (v w : V),
          Tendsto (fun s ↦ ∫ z, η z * (α + ddC n X (u s)).val (achart V a) z ![v,w] ∂coordHaar n)
            (𝓝[>] 0) (𝓝 ((R a).act η ![v,w])) :=
  KAWA.Elliptic.ratio_approximation hp ha hv

-- Pass from local realizations to potentials without changing the coefficient.
example :
    ∃ c : ℝ, 0 < c ∧ HasGlobalPotential hp α c ∧
      c * ((n : ℝ) * mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))) =
        topPowerIntegral hp α := by
  obtain ⟨hm,hc,h⟩ := KAWA.Elliptic.ratio_realization hp ha hv
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  exact ⟨_,hc,global_of_local hp h,div_mul_cancel₀ _ (mul_pos hn hm).ne'⟩

-- Extract an upper semicontinuous representative and its finite integral.
example :
    ∃ c : ℝ, 0 < c ∧ ∃ ψ : X → WithBot ℝ, RepresentsCurrent hp α c ψ ∧
      UpperSemicontinuous ψ ∧ (∀ᵐ x ∂μ(hp), ψ x ≠ ⊥) ∧
        Integrable (fun x ↦ (ψ x).unbotD 0) μ(hp) := by
  obtain ⟨_,hc,ψ,hψ⟩ := KAWA.Elliptic.ratio_potential hp ha hv
  refine ⟨_,hc,ψ,hψ,?_⟩
  obtain ⟨_,_,hu,hf,hi,_⟩ := hψ
  exact ⟨hu,hf,hi⟩

-- The exact trace bound depends on the two intersection numbers.
example :
    let m := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    ∃ ψ : X → WithBot ℝ, RepresentsCurrent hp α (topPowerIntegral hp α / ((n : ℝ) * m)) ψ ∧
      ∃ u : ℝ → FunR, (∀ s > 0, ∀ x,
        topPowerIntegral hp α / m ≤ metricTrace hp (α + ddC n X (u s)) x) ∧
        ∀ g : FunR, Tendsto (fun s ↦ ∫ x, g x * u s x ∂μ(hp)) (𝓝[>] 0)
          (𝓝 (∫ x, g x * (ψ x).unbotD 0 ∂μ(hp))) := by
  obtain ⟨hm,_,ψ,hr,u,_,_,ht,_,hw,_⟩ := KAWA.Elliptic.ratio_approximation hp ha hv
  refine ⟨ψ,hr,u,fun s hs x ↦ ?_,hw⟩
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  exact (show topPowerIntegral hp α / mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n)) =
    (n : ℝ) * (topPowerIntegral hp α / ((n : ℝ) *
      mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n)))) by field_simp).trans_le (ht s hs x)

assert_no_sorry KAWA.Elliptic.prescribed_volume
assert_no_sorry KAWA.Elliptic.normalized_volume
assert_no_sorry KAWA.Elliptic.ratio_realization
assert_no_sorry KAWA.Elliptic.ratio_potential
assert_no_sorry KAWA.Elliptic.ratio_approximation
#print axioms KAWA.Elliptic.prescribed_volume
#print axioms KAWA.Elliptic.normalized_volume
#print axioms KAWA.Elliptic.ratio_realization
#print axioms KAWA.Elliptic.ratio_potential
#print axioms KAWA.Elliptic.ratio_approximation

end KAWA.Elliptic
