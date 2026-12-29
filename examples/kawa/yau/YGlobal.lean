module

public import YWeak
public import YGerm
public import YCurve

/-! # Global integral representatives of the nef and strict current constructions -/

public section
noncomputable section
namespace KAWA.Yau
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

variable [NeZero n] [ConnectedSpace X]

/-- All coefficients of every compatible local realization come from one
global upper semicontinuous integrable potential. -/
theorem global_of_local (hp : IsKahler p) {t : ℝ} (hr : HasLocalRealization hp α t) :
    HasGlobalPotential hp α t := by
  apply identify_potential hp hr
  intro ν hν hm
  exact weak_poisson_ereal hp ν (metricTrace hp α) hm

/-- An unconditional potential for a nef class, with nonnegative current. -/
theorem nef_potential (hp : IsKahler p) (ha : IsNef n X (classOf n X α)) :
    HasGlobalPotential hp α 0 :=
  global_of_local hp (nef_realization hp ha)

/-- The positive ratio in arbitrary positive dimension still requires the
smooth prescribed volume theorem. No weak Poisson premise is used. -/
theorem ratio_potential (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (hy : ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x) :
    let M := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let t := topPowerIntegral hp α / ((n : ℝ) * M)
    0 < M ∧ 0 < t ∧ HasGlobalPotential hp α t := by
  obtain ⟨hM,ht,hr⟩ := ratio_realization hp ha hv hy
  exact ⟨hM,ht,global_of_local hp hr⟩

section Curve
variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (Fin 1 → ℂ) Z]
  [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
  {b a : ↥(closedForms 1 Z)}

/-- The sharp strict coefficient on curves with no analytic input. -/
theorem curve_ratio_potential (hb : IsKahler b)
    (ha : IsNef 1 Z (classOf 1 Z a)) (hv : 0 < topPowerIntegral hb a) :
    let M := mixedPowerIntegral hb a (Finset.univ.erase (0 : Fin 1))
    let t := topPowerIntegral hb a / ((1 : ℝ) * M)
    0 < M ∧ 0 < t ∧ HasGlobalPotential hb a t := by
  obtain ⟨hM,ht,hr⟩ := curve_ratio_realization hb ha hv
  exact ⟨hM,ht,global_of_local hb hr⟩
end Curve

end KAWA.Yau
