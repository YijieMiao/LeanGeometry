module

public import YParam
public import MScalarRigidity
public import DifferentialGeometry.Analysis.Heat.Kernel.Representation
public import LeanGeometry.Bridges.Kahler.RealModel

/-! # Heat regularization of a finite measure at unit time -/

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

local notation "J" => realEuclideanModel n

private theorem fixed_density (hp : IsKahler p) (ν : @Measure X (borel X))
    [IsFiniteMeasure ν] {K : ℝ → X → X → ℝ}
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod ((J).prod J)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × (X × X) ↦ K p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    {s : ℝ} (hs : 0 < s) :
    ∃ ρ : FunR, (∀ y, ρ y = ∫ x, K s x y ∂ν) ∧
      ∀ g : FunR, (∫ x, ∫ y, K s x y * g y ∂μ(hp) ∂ν) = ∫ y, g y * ρ y ∂μ(hp) := by
  have hslice : ContMDiff ((J).prod J) 𝓘(ℝ, ℝ) ∞ (K s).uncurry := by
    exact hk.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun _ ↦ ⟨hs, mem_univ _⟩)
  let : IsFiniteMeasure μ(hp) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let ρ : C^∞⟮J, X; ℝ⟯ := ⟨_, integral_contMDiff ν hslice⟩
  exact ⟨smoothRealModelEquiv.symm ρ, fun _ ↦ rfl,
    fun g ↦ kernel_pairing ν μ(hp) hslice.continuous g.contMDiff.continuous⟩

open DifferentialGeometry.Analysis.Heat.Kernel
attribute [local instance] realEuclideanModel_finrank_ne_zero

/-- Every positive heat time regularizes the measure. One smooth density
works jointly for evaluation at all points and against all smooth tests. -/
theorem heat_density_of_pos [NeZero n] (hp : IsKahler p) (ν : @Measure X (borel X))
    [IsFiniteMeasure ν] {s : ℝ} (hs : 0 < s) :
    ∃ ρ : FunR, (∀ y, ρ y = ∫ x, heatKernel (realMetric hp) s x y ∂ν) ∧
      ∀ g : FunR, (∫ x, ∫ y, heatKernel (realMetric hp) s x y * g y ∂μ(hp) ∂ν) =
        ∫ y, g y * ρ y ∂μ(hp) :=
  fixed_density hp ν (K := heatKernel (realMetric hp)) (contMDiffOn_heatKernel _) hs

/-- Unit-time smoothing in the weak Poisson identity. -/
theorem heat_density [NeZero n] (hp : IsKahler p) (ν : @Measure X (borel X))
    [IsFiniteMeasure ν] :
    ∃ ρ : FunR, (∀ y, ρ y = ∫ x, heatKernel (realMetric hp) 1 x y ∂ν) ∧
      ∀ g : FunR, (∫ x, ∫ y, heatKernel (realMetric hp) 1 x y * g y ∂μ(hp) ∂ν) =
        ∫ y, g y * ρ y ∂μ(hp) :=
  heat_density_of_pos hp ν one_pos

end KAWA.Yau
