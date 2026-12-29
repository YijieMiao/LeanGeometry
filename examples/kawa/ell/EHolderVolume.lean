module

public import ERealizeData
public import EHolderPath

/-! # The prescribed-volume and mass problems under interior Hölder regularity improvement

The sole analytic hypothesis is smooth regularity of positive C² solutions with locally Hölder real Hessian
of the logarithmic equation with a smooth right side. The proof chooses
a base point inside the continuation argument. The local realization
conclusion concerns the mass functional of the class. -/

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

/-- A smooth positive density determines a Kähler form cohomologous to
the given form, up to scaling the density, conditional on regularity. -/
theorem prescribed_of_holder_regular (hp : IsKahler p)
    (hreg : ∀ (q : ↥(closedForms n X)) (_ : IsKahler q) (F : FunR) (u : X → ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) →
      LocallyHolderHessian n (1/2) u →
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
  let x₀ : X := Classical.choice (inferInstance : Nonempty X)
  obtain ⟨F, _, hratio⟩ := rebase_density hp hb ρ hρ
  have hpath := path_exists_of_holder_regular hb F x₀
    (fun q hq r c u hs hH he ↦ hreg q hq (r • F - ContMDiffMap.const c) u hs hH he)
  obtain ⟨k, u, hk, _, hq, he⟩ := hpath 1 (right_mem_Icc.mpr zero_le_one)
  refine ⟨b + ddC n X u, k, hq, (class_eq_iff n X _ _).mpr ⟨u, rfl⟩, hk,
    (hratio _ k).mp ?_⟩
  simpa only [one_mul] using he

/-- For densities of the prescribed total mass there is exactly one
smooth potential with supremum zero, conditional on regularity. -/
theorem normalized_of_holder_regular (hp : IsKahler p)
    (hreg : ∀ (q : ↥(closedForms n X)) (_ : IsKahler q) (F : FunR) (u : X → ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) →
      LocallyHolderHessian n (1/2) u →
      (∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix q j z + chartLevi u j z).PosDef ∧
        Real.log ((metricMatrix q j z + chartLevi u j z).det.re /
          (metricMatrix q j z).det.re) = F (j.val.symm z)) →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ u) :
    ∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (F : FunR),
      (∫ x, (Real.exp (F x) - 1) ∂μ(hb)) = 0 →
      ∃! u : FunR, sSup (Set.range ⇑u) = 0 ∧ IsKahler (b + ddC n X u) ∧
        ∀ x, relativeDet hb (b + ddC n X u) x = Real.exp (F x) :=
  (prescribed_iff_normalized hp).mp (prescribed_of_holder_regular hp hreg)

/-- For a nef class of positive top self-intersection, realize the ratio
of intersection numbers locally, conditional on elliptic regularity. -/
theorem ratio_realization_of_holder_regular (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (hreg : ∀ (q : ↥(closedForms n X)) (_ : IsKahler q) (F : FunR) (u : X → ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) →
      LocallyHolderHessian n (1/2) u →
      (∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix q j z + chartLevi u j z).PosDef ∧
        Real.log ((metricMatrix q j z + chartLevi u j z).det.re /
          (metricMatrix q j z).det.re) = F (j.val.symm z)) →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ u) :
    let M := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let t := topPowerIntegral hp α / ((n : ℝ) * M)
    0 < M ∧ 0 < t ∧ HasLocalRealization hp α t :=
  ratio_realization hp ha hv (prescribed_of_holder_regular hp hreg)

end KAWA.Elliptic
