module

public import ERealizeData
public import EContinue

/-! # From elliptic continuation to the mass coefficient

This is a conditional reduction for compact connected Kähler manifolds of
positive complex dimension. Two analytic assertions are still hypotheses.
The first bounds all positive spatial derivative orders locally, uniformly
over normalized smooth solutions on each fixed path. The second gives
smooth regularity of positive C² solutions with smooth logarithmic data.
Neither assertion is proved here. No prescribed-volume existence theorem
is an input.

The output of the last theorem is the simultaneous local realization of
the mass functional. It does not assert a global current with analytic
singularities or the full conclusion of KAWA Theorem 4.9.
-/

public section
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

variable [NeZero n] [ConnectedSpace X]

/-- Conditional smooth prescribed-volume existence. The base of the
continuity path can differ from the reference used for the density. -/
theorem prescribed_of_bounds_regular (hp : IsKahler p)
    (x₀ : X)
    (hB : ∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (F : FunR),
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        ∃ W : Set V, IsOpen W ∧ z ∈ W ∧ W ⊆ e.val.target ∧
          ∀ m : ℕ, 0 < m → ∃ C : ℝ,
            ∀ s ∈ Icc (0 : ℝ) 1, ∀ (k : ℝ) (u : FunR), 0 < k → u x₀ = 0 →
              IsKahler (b + ddC n X u) →
              (∀ x, relativeDet hb (b + ddC n X u) x = k * Real.exp (s * F x)) →
              ∀ y ∈ W, ‖iteratedFDeriv ℝ m (u ∘ e.val.symm) y‖ ≤ C)
    (hreg : ∀ (q : ↥(closedForms n X)) (_ : IsKahler q) (F : FunR) (u : X → ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) →
      (∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix q j z + chartLevi u j z).PosDef ∧
        Real.log ((metricMatrix q j z + chartLevi u j z).det.re /
          (metricMatrix q j z).det.re) = F (j.val.symm z)) →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ u) :
    ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x := by
  intro b hb ρ hρ
  obtain ⟨F, _, hratio⟩ := rebase_density hp hb ρ hρ
  have hpath := path_exists_of_local_bounds hb F x₀ (hB b hb F)
    (fun q hq r c u hs he ↦ hreg q hq (r • F - ContMDiffMap.const c) u hs he)
  obtain ⟨k, u, hk, _, hq, he⟩ := hpath 1 (right_mem_Icc.mpr zero_le_one)
  refine ⟨b + ddC n X u, k, hq, (class_eq_iff n X _ _).mpr ⟨u, rfl⟩, hk,
    (hratio _ k).mp ?_⟩
  simpa only [one_mul] using he

/-- Conditional form of Tosatti (1.1) for compatible smooth logarithmic
data, with the potential uniquely normalized by its supremum. -/
theorem normalized_of_bounds_regular (hp : IsKahler p)
    (x₀ : X)
    (hB : ∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (F : FunR),
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        ∃ W : Set V, IsOpen W ∧ z ∈ W ∧ W ⊆ e.val.target ∧
          ∀ m : ℕ, 0 < m → ∃ C : ℝ,
            ∀ s ∈ Icc (0 : ℝ) 1, ∀ (k : ℝ) (u : FunR), 0 < k → u x₀ = 0 →
              IsKahler (b + ddC n X u) →
              (∀ x, relativeDet hb (b + ddC n X u) x = k * Real.exp (s * F x)) →
              ∀ y ∈ W, ‖iteratedFDeriv ℝ m (u ∘ e.val.symm) y‖ ≤ C)
    (hreg : ∀ (q : ↥(closedForms n X)) (_ : IsKahler q) (F : FunR) (u : X → ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) →
      (∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix q j z + chartLevi u j z).PosDef ∧
        Real.log ((metricMatrix q j z + chartLevi u j z).det.re /
          (metricMatrix q j z).det.re) = F (j.val.symm z)) →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ u) :
    ∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (F : FunR),
      (∫ x, (Real.exp (F x) - 1) ∂μ(hb)) = 0 →
      ∃! u : FunR, sSup (Set.range ⇑u) = 0 ∧ IsKahler (b + ddC n X u) ∧
        ∀ x, relativeDet hb (b + ddC n X u) x = Real.exp (F x) :=
  (prescribed_iff_normalized hp).mp (prescribed_of_bounds_regular hp x₀ hB hreg)

/-- The mass coefficient of the nef class under the two explicit analytic
hypotheses. The smooth solver is derived by continuation. -/
theorem ratio_realization_of_bounds_regular (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (x₀ : X)
    (hB : ∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (F : FunR),
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        ∃ W : Set V, IsOpen W ∧ z ∈ W ∧ W ⊆ e.val.target ∧
          ∀ m : ℕ, 0 < m → ∃ C : ℝ,
            ∀ s ∈ Icc (0 : ℝ) 1, ∀ (k : ℝ) (u : FunR), 0 < k → u x₀ = 0 →
              IsKahler (b + ddC n X u) →
              (∀ x, relativeDet hb (b + ddC n X u) x = k * Real.exp (s * F x)) →
              ∀ y ∈ W, ‖iteratedFDeriv ℝ m (u ∘ e.val.symm) y‖ ≤ C)
    (hreg : ∀ (q : ↥(closedForms n X)) (_ : IsKahler q) (F : FunR) (u : X → ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) →
      (∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix q j z + chartLevi u j z).PosDef ∧
        Real.log ((metricMatrix q j z + chartLevi u j z).det.re /
          (metricMatrix q j z).det.re) = F (j.val.symm z)) →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ u) :
    let M := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let t := topPowerIntegral hp α / ((n : ℝ) * M)
    0 < M ∧ 0 < t ∧ HasLocalRealization hp α t :=
  ratio_realization hp ha hv (prescribed_of_bounds_regular hp x₀ hB hreg)

end KAWA.Elliptic
