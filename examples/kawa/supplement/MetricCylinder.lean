module

public import MetricSeed
public import JetInduction

/-!
# Uniform real coordinate estimates for the Kähler–Ricci equation

Specialize the spatial induction to the metric and inverse metric.
Both the coefficient family and its Lipschitz bound come from local
metric comparison. The permitted time length is fixed before the profile.
-/

public section
noncomputable section
namespace KAWA.OpenDomain
open Matrix Complex Set Filter KAWA.Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1800000

variable {n : ℕ} {ι : Type} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => Matrix ι ι ℝ
local notation "D" => SourceLinearMap EU Mat
local notation "Der" => SourceLinearMap V Mat
local notation "d(" i ")" => (Pi.single (i : Fin n) (1 : ℂ))
local notation "H(" g "," z ")" => fderiv ℝ (fderiv ℝ g) z

variable [DecidableEq ι] [Nonempty ι]
local notation "J(" t ")" => Icc (0 : ℝ) (t : ℝ)
local notation "PP" => ParabolicPoint EU


variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]

local notation "B₂" => SourceLinearMap EU D

theorem metric_spatial_jet_bounds (k : ℕ) (K : Set M) (hk : IsCompact K)
    (hK : ∀ A ∈ K, A.PosDef) (e : Chart n X) (L : EU ≃L[ℝ] V)
    (o : EU) (r : ℝ) (B : ℝ≥0) :
    ∀ᶠ R : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), ∃ W : ℝ≥0, 0 < W ∧ ∀ d : ℝ≥0, ∀ b : EU → Mat,
      (∀ z ∈ Metric.closedBall o r, ContDiffAt ℝ ∞ b z) →
      ∃ C : ℝ≥0, ∀ x : EU, Metric.closedBall x (R : ℝ) ⊆ Metric.closedBall o r →
      MapsTo L (Metric.closedBall x (R : ℝ)) e.val.target →
      ∀ T : ℝ≥0, 0 < T → T ≤ W → ∀ s : ℝ, 0 ≤ s →
      ∀ (w₀ : ↥(closedForms n X)) (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)),
      IsKahlerRicciFlowOn w₀ w τ → ENNReal.ofReal (s+T) < τ →
      let G := fun t ↦ metricMatrix (w (s+t)) e ∘ L
      LowerFields L K B (cylinder x R T) G →
      (d = 0 → ∀ z ∈ Metric.closedBall x (R : ℝ), G 0 z = b z) →
      ∀ t : ℝ, d ≤ t → t ≤ T → ∀ j ≤ k, ‖iteratedFDeriv ℝ j (G t) x‖ ≤ C := by
  have h := spatial_jet_bounds k K hk hK (seedPrincipal L) (seedForcing L) seedInverseGradient
    (contDiff_seedPrincipal L) (contDiff_seedForcing L) contDiff_seedInverseGradient
    (seedWeightedForcing L) ((contDiff_seedWeightedForcing L).of_le (by simp))
    (seedWeightedForcing_eq L) o r B
  filter_upwards [h] with R hR
  obtain ⟨W,hW,hc⟩ := hR
  refine ⟨W,hW,?_⟩
  intro d b hb
  obtain ⟨C,hC⟩ := hc d b hb B
  refine ⟨C,?_⟩
  intro x hx hxe T hT hTW s hs w₀ τ w hw hτ G hg hi
  let y := fun t z ↦ (G t z)⁻¹
  have hJ : JetBounds B (cylinder x R T) G y :=
    ⟨hg.norm,hg.deriv,hg.lip,hg.inv_norm,hg.inv_lip⟩
  have hA : SymbolBounds K B (cylinder x R T) (fun t z ↦ seedPrincipal L (y t z)) := by
    have heq : (fun t z ↦ seedPrincipal L (y t z)) =
        (fun t z ↦ complexHeatMatrix L (G t z)) :=
      funext fun t ↦ funext fun z ↦ seedPrincipal_apply L _
    rw [heq]
    exact ⟨hg.principal_mem,hg.principal_norm,hg.principal_lip⟩
  obtain ⟨hG,hy,he⟩ := hw.metric_seed e L hs hτ
  exact hC x hx T hT hTW _ (e.val.open_target.preimage L.continuous) hxe G y hG hy
    (fun t ht z hz ↦ (he t ht z hz).2.1)
    (fun t ht z hz ↦ (he t ht z hz).2.2) hA hJ hi

end KAWA.OpenDomain
