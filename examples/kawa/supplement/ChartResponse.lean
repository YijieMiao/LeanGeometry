module

public import GlobalDefects
public import LeanGeometry.KahlerRicciFlow.HeatApproximation
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Identifying a global heat response from the values on a short strip

Time derivatives of equal traces agree by uniqueness on the closed strip,
including both endpoints. At spatial points in the local chart the complex
trace Laplacian is evaluated after the change of chart. Outside that chart,
the compact image of the closed spatial ball supplies a neighborhood where
the potential vanishes.
-/

public section
noncomputable section
namespace KAWA

open Set Filter Cutoff LeanGeometry
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal Matrix.Norms.Elementwise Topology Manifold ContDiff Classical

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1800000

variable {n : ℕ} {ι : Type*} [Fintype ι]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ℝ → ↥(closedForms n X)} {s : Finset X}
    {K U : X → Set (Fin n → ℂ)} {e : X → Chart n X} {α : ℝ}

local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "D" => (potentialDomain s e K U α)
local notation "P" => ChartPoints s K

private theorem response_time {δ : ℝ≥0} (hδ : 0 < δ) (h1 : δ ≤ 1)
    (v : ↥D) (x : X) (t : ↥J) (ht : t.val ≤ δ)
    (g : ℝ → ℝ) (hg : DifferentiableAt ℝ g t.val)
    (he : ∀ r ∈ Icc (0 : ℝ) (δ : ℝ), potentialValue v (x,r) = g r) :
    v.val.2.1.val.1 (x,t) = deriv g t.val := by
  have hsub : Icc (0 : ℝ) (δ : ℝ) ⊆ J :=
    Icc_subset_Icc_right (by exact_mod_cast h1)
  have hm : t.val ∈ Icc (0 : ℝ) (δ : ℝ) := ⟨t.property.1, ht⟩
  have hd : HasDerivWithinAt g (v.val.2.1.val.1 (x,t)) (Icc (0 : ℝ) (δ : ℝ)) t.val :=
    (((v.property.1 x).2 t).mono hsub).congr (fun _ h => (he _ h).symm) (he _ hm).symm
  have hu := (uniqueDiffOn_Icc (show (0 : ℝ) < δ by exact_mod_cast hδ)).uniqueDiffWithinAt hm
  exact (hd.derivWithin hu).symm.trans (hg.hasDerivAt.hasDerivWithinAt.derivWithin hu)

private theorem cutoff_time_diff {c : EU} {b δ : ℝ≥0} {χ : EU → ℝ}
    (hs : tsupport χ ⊆ Metric.closedBall c (b : ℝ))
    {u : ℝ → EU → ℝ} (hu : IsParabolicC2On (cylinder c b δ) u)
    (y : EU) (t : ℝ) (ht : t ∈ Icc 0 (δ : ℝ)) :
    DifferentiableAt ℝ (fun r => χ y * u r y) t := by
  by_cases hy : y ∈ tsupport χ
  · exact (hu.2 (parabolicPoint t y) ⟨ht, hs hy⟩).const_mul (χ y)
  · have hz : χ y = 0 := by_contra fun h => hy (subset_tsupport χ h)
    simp [hz]

variable [T2Space X]

private theorem response_zero_near
    (L : EU ≃L[ℝ] V) (a : Chart n X) {c : EU} {b : ℝ≥0}
    (hm : MapsTo L (Metric.closedBall c (b : ℝ)) a.val.target)
    {χ : EU → ℝ} (hs : tsupport χ ⊆ Metric.closedBall c (b : ℝ))
    {g : X → ℝ} {u : EU → ℝ}
    (hin : ∀ x ∈ a.val.source, g x = χ (L.symm (a.val x)) * u (L.symm (a.val x)))
    (hout : ∀ x ∉ a.val.source, g x = 0)
    {x : X} (hx : x ∉ a.val.source) : g =ᶠ[𝓝 x] 0 := by
  let B := Metric.closedBall c (b : ℝ)
  let f := a.val.symm ∘ L
  have hi : IsCompact (f '' B) := (isCompact_closedBall _ _).image_of_continuousOn
    (a.val.continuousOn_symm.comp L.continuous.continuousOn hm)
  have hn : x ∉ f '' B := by
    rintro ⟨y,hy,rfl⟩
    exact hx (a.val.map_target (hm hy))
  filter_upwards [hi.isClosed.isOpen_compl.mem_nhds hn] with z hz
  by_cases h : z ∈ a.val.source
  · have he : χ (L.symm (a.val z)) = 0 := by
      by_contra he'
      apply hz
      refine ⟨_, hs (subset_tsupport χ he'), ?_⟩
      exact (congrArg a.val.symm (L.apply_symm_apply _)).trans (a.val.left_inv h)
    rw [hin z h, he, zero_mul]
    rfl
  · exact hout z h

omit [T2Space X] in
private theorem chartLevi_zero_near (j : Chart n X) {z : V} (hz : z ∈ j.val.target)
    {g : X → ℝ} (he : g =ᶠ[𝓝 (j.val.symm z)] 0) : chartLevi g j z = 0 := by
  have hc := j.val.continuousOn_symm.continuousAt (j.val.open_target.mem_nhds hz)
  have hg : g ∘ j.val.symm =ᶠ[𝓝 z] 0 := he.comp_tendsto hc
  unfold chartLevi
  rw [(hg.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
  ext i k
  simp [leviMatrix, leviValue]
  rfl

variable [CompactSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

private theorem response_trace (L : EU ≃L[ℝ] V) (a j : Chart n X)
    {ω₀ : ↥(closedForms n X)} (hp : IsKahler ω₀)
    {z : V} (hz : z ∈ j.val.target) (hx : j.val.symm z ∈ a.val.source)
    {g : X → ℝ} {F : EU → ℝ}
    (hin : ∀ x ∈ a.val.source, g x = F (L.symm (a.val x)))
    (hg : ContDiffAt ℝ 2 (g ∘ a.val.symm) (a.val (j.val.symm z))) :
    let y := L.symm (a.val (j.val.symm z))
    ((metricMatrix ω₀ j z)⁻¹ * chartLevi g j z).trace.re =
      matrixLap (complexHeatMatrix L (metricMatrix ω₀ a (L y))) (fderiv ℝ (fderiv ℝ F) y) := by
  have he : g ∘ a.val.symm =ᶠ[𝓝 (a.val (j.val.symm z))] F ∘ L.symm := by
    filter_upwards [a.val.open_target.mem_nhds (a.val.map_source hx)] with y hy
    simp only [Function.comp_apply, hin _ (a.val.map_target hy), a.val.right_inv hy]
  dsimp only
  rw [trace_chartLevi_change hp j a hz hx hg, matrixLap_complexHeatMatrix,
    L.apply_symm_apply, chartLevi, (he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]

private theorem response_in_chart (L : EU ≃L[ℝ] V) (a j : Chart n X)
    {c : EU} {b δ : ℝ≥0} (hδ : 0 < δ) (h1 : δ ≤ 1)
    (hp : ∀ t ∈ J, IsKahler (w t))
    (hm : MapsTo L (Metric.closedBall c (b : ℝ)) a.val.target)
    {χ : EU → ℝ} (hs : tsupport χ ⊆ Metric.closedBall c (b : ℝ))
    {u : ℝ → EU → ℝ} (hu : IsParabolicC2On (cylinder c b δ) u)
    (v : ↥D)
    (hin : ∀ t ∈ Icc (0 : ℝ) (δ : ℝ), ∀ x ∈ a.val.source,
      potentialValue v (x,t) = χ (L.symm (a.val x)) * u t (L.symm (a.val x)))
    (hout : ∀ t ∈ Icc (0 : ℝ) (δ : ℝ), ∀ x ∉ a.val.source, potentialValue v (x,t) = 0)
    {z : V} (hz : z ∈ j.val.target) (t : ↥J) (ht : t.val ≤ δ)
    (hg : ∀ y ∈ a.val.target, ContDiffAt ℝ 2
      ((fun x => potentialValue v (x,t.val)) ∘ a.val.symm) y) :
    v.val.2.1.val.1 (j.val.symm z,t) -
        ((metricMatrix (w t.val) j z)⁻¹ *
          chartLevi (fun x => potentialValue v (x,t.val)) j z).trace.re =
      cutoffHeatValue L w a χ u (j.val.symm z) t.val := by
  let x := j.val.symm z
  have htime : t.val ∈ Icc (0 : ℝ) (δ : ℝ) := ⟨t.property.1, ht⟩
  by_cases hx : j.val.symm z ∈ a.val.source
  · let y := L.symm (a.val x)
    have hdt := response_time hδ h1 v x t ht (fun r => χ y * u r y)
      (cutoff_time_diff hs hu y t.val htime) (fun r hr => hin r hr x hx)
    have htr := response_trace L a j (hp _ t.property) hz hx
      (g := fun q => potentialValue v (q,t.val)) (F := χ * u t.val)
      (hin _ htime) (hg _ (a.val.map_source hx))
    simpa only [cutoffHeatValue, ite_eq_left hx] using! congrArg₂ (· - ·) hdt htr
  · have hdt := response_time hδ h1 v x t ht (fun _ => 0) (by fun_prop)
      (fun r hr => hout r hr x hx)
    have hzero := response_zero_near L a hm hs (g := fun q => potentialValue v (q,t.val))
      (u := u t.val) (hin _ htime) (hout _ htime) hx
    have htr := chartLevi_zero_near j hz hzero
    dsimp only [x] at hdt
    rw [hdt, htr]
    simp [cutoffHeatValue, hx]

/-- A potential realizing the supported chart expression on the short
strip has exactly the local cutoff heat response at every representative
in the measuring atlas, including the two time faces. -/
theorem chartHeat_eq_cutoffHeatValue (L : EU ≃L[ℝ] V) (a : Chart n X)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hp : ∀ t ∈ J, IsKahler (w t))
    {c : EU} {b δ : ℝ≥0} (hδ : 0 < δ) (h1 : δ ≤ 1)
    (hm : MapsTo L (Metric.closedBall c (b : ℝ)) a.val.target)
    {χ : EU → ℝ} (hs : tsupport χ ⊆ Metric.closedBall c (b : ℝ))
    {u : ℝ → EU → ℝ} (hu : IsParabolicC2On (cylinder c b δ) u)
    (v : ↥D)
    (hin : ∀ t ∈ Icc (0 : ℝ) (δ : ℝ), ∀ x ∈ a.val.source,
      potentialValue v (x,t) = χ (L.symm (a.val x)) * u t (L.symm (a.val x)))
    (hout : ∀ t ∈ Icc (0 : ℝ) (δ : ℝ), ∀ x ∉ a.val.source, potentialValue v (x,t) = 0)
    (p : P) (ht : p.2.val.1 ≤ δ) :
    chartHeat (fun q => metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) v p =
      cutoffHeatValue L w a χ u (chartPoint e p).1 p.2.val.1 := by
  exact response_in_chart L a (e p.1) hδ h1 hp hm hs hu v hin hout
    ((hK p.1).2 p.2.property.2) ⟨_, p.2.property.1⟩ ht
    (potentialValue_contDiffAt hc ho hk v _ p.2.property.1 a)

end KAWA
