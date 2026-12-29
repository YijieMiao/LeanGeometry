module

public import CTAnalyticNull
public import CTNormalAnalytic
public import CTNormalDensityAnalytic
public import CTResolvedMass
public import CTBarrier
public import SectionRegularLimit

/-! # From one endpoint log model to the two inclusions in the flow argument

The model is an input here. Its existence from nefness and noncollapse
and the comparison with integration on arbitrary analytic images are open.
-/

public section
noncomputable section
namespace KAWA.CT
open Filter Set Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold Topology ContDiff

set_option maxHeartbeats 1400000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {m n : ℕ} {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) Y] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ,Fin m → ℂ) ω Y] [IsManifold 𝓘(ℂ,Fin n → ℂ) ω X]
  [T2Space Y] [CompactSpace Y] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)} {b : ↥(closedForms m Y)}
  {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "P" => (Fin m → ℂ)
local notation "Q" => (Fin n → ℂ)
local notation "F" => C^ω⟮𝓘(ℂ,P), Y; 𝓘(ℂ,Q), X⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel m) Y (realMetric h)

open TopologicalSpace
open scoped ComplexOrder MatrixOrder
variable {u : X → WithBot ℝ} {c : ℝ}

theorem flow_from_model (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T)
    (ht : 0 < T) (hα : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp)
    (hm : ∀ x, LogModelAt n u x) (hc : 0 < c) (hl : ∀ x, UpperLeviAt p α c u x) :
    IsAnalyticSubvariety Q {x | u x = ⊥} ∧ singularitySet w T ⊆ {x | u x = ⊥} ∧
    ∀ (U : Opens X) [Nonempty U], (∀ x ∈ U, u x ≠ ⊥) →
      ∃ g : ↥(closedForms n U), OpenDomain.IsKahler g ∧ SmoothTerminalOn U w T g := by
  have hh := fun x ↦ (hm x).weak
  have hcu := continuous_iff_continuousAt.mpr (fun x ↦ (hh x).continuousAt)
  exact ⟨weakModel_poles hh,smooth_limit_of_poles hp hw ht hα u hcu.upperSemicontinuous
    (fun x hx ↦ ⟨(hh x).continuousAt,(hm x).smooth hx⟩) hc ((upperLevi_iff hm).mp hl)⟩

/-- Nonnegative endpoint intersection for any compact Kähler parameter space. -/
theorem endpoint_nonnegative (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T)
    (ht : 0 < T) (hb : IsKahler b) (f : F)
    (hα : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp) :
    0 ≤ topPowerIntegral hb (holomorphicPull f α) := by
  apply ge_of_tendsto (tendsto_pullback_volume_endpoint hp hw ht hb f hα)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with t ht' h0
  have hk := hw.2.2.choose t ⟨le_of_lt h0,ht'⟩
  apply mul_nonneg (Nat.cast_nonneg _)
  apply integral_nonneg
  intro y
  let e := achart P y
  have he : y ∈ e.val.source := mem_chart_source _ _
  let j := achart Q (f y)
  have hj : f (e.val.symm (e.val y)) ∈ j.val.source := by
    rw [e.val.left_inv he]; exact mem_chart_source _ _
  rw [relativeDet_chart hb _ e he,metricMatrix_holomorphicPull f (w t) e j (e.val.map_source he) hj]
  apply div_nonneg _ (metricMatrix_det_pos hb _ (e.val.map_source he)).le
  exact (Complex.nonneg_iff.mp ((metricMatrix_posDef hk j (j.val.map_source hj)).posSemidef.conjTranspose_mul_mul_same _).det_nonneg).1

/-- A finite witness at a possibly critical point suffices for positive
intersection. The immersion witness can be at a different point. -/
theorem endpoint_positive_of_finite [PreconnectedSpace Y]
    (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T) (ht : 0 < T)
    (hα : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp)
    (hm : ∀ x, LogModelAt n u x) (hc : 0 < c) (hl : ∀ x, UpperLeviAt p α c u x)
    (hb : IsKahler b) (f : F) {y z : Y}
    (hy : Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f y)) (hz : u (f z) ≠ ⊥) :
    0 < topPowerIntegral hb (holomorphicPull f α) := by
  apply (endpoint_nonnegative hp hw ht hb f hα).lt_of_ne
  intro he
  have hs := image_singular_of_top_zero hp hw ht hb f hy hα he.symm
  exact hz ((flow_from_model hp hw ht hα hm hc hl).2.1 (hs (mem_range_self z)))


/-- Application to any given family of compact parametrizations. Only
coverage of the poles is needed. Both reverse inclusions are proved.
The hypotheses do not assert that the union is the null locus. -/
theorem flow_from_covered_model [PreconnectedSpace X]
    (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T)
    (ht : 0 < T) (hα : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp)
    (hm : ∀ x, LogModelAt n u x) (hc : 0 < c) (hl : ∀ x, UpperLeviAt p α c u x)
    {x₀ : X} (hx : u x₀ ≠ ⊥)
    {ι : Type*} {k : ι → ℕ} {M : ι → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Fin (k i) → ℂ) (M i)]
    [∀ i, IsManifold 𝓘(ℂ,Fin (k i) → ℂ) ω (M i)] [∀ i, T2Space (M i)]
    [∀ i, CompactSpace (M i)] [∀ i, PreconnectedSpace (M i)]
    {q : ∀ i, ↥(closedForms (k i) (M i))} (hq : ∀ i, IsKahler (q i))
    (f : ∀ i, C^ω⟮𝓘(ℂ,Fin (k i) → ℂ), M i; 𝓘(ℂ,Q), X⟯)
    (hi : ∀ i, ∃ y : M i, Injective (mfderiv 𝓘(ℂ,Fin (k i) → ℂ) 𝓘(ℂ,Q) (f i) y))
    (hz : ∀ i, topPowerIntegral (hq i) (holomorphicPull (f i) α) = 0)
    (hcover : ∀ x, u x = ⊥ → ∃ i, x ∈ range (f i)) :
    singularitySet w T = {x | u x = ⊥} ∧
    singularitySet w T = ⋃ i, range (f i) ∧
    IsAnalyticSubvariety Q (singularitySet w T) ∧
    (∀ Ω : PositiveVolume n X, Integrable (fun x ↦ (u x).unbotD 0) (positiveVolumeMeasure hp Ω) ∧
      ∀ᵐ x ∂positiveVolumeMeasure hp Ω, u x ≠ ⊥) ∧
    ∃ U : Opens X, (U : Set X) = (singularitySet w T)ᶜ ∧ x₀ ∈ U ∧
      ∃ (_hU : Nonempty U) (g : ↥(closedForms n U)), OpenDomain.IsKahler g ∧ SmoothTerminalOn U w T g := by
  obtain ⟨ha,hs,hr⟩ := flow_from_model hp hw ht hα hm hc hl
  have h1 : {x | u x = ⊥} ⊆ ⋃ i, range (f i) := fun x h ↦ mem_iUnion.mpr (hcover x h)
  have h2 : (⋃ i, range (f i)) ⊆ singularitySet w T := by
    apply iUnion_subset
    intro i
    obtain ⟨y,hy⟩ := hi i
    exact image_singular_of_top_zero hp hw ht (hq i) (f i) hy hα (hz i)
  have he := Subset.antisymm hs (h1.trans h2)
  have hd := weakModel_dense (fun x ↦ (hm x).weak) hx
  let U : Opens X := ⟨(singularitySet w T)ᶜ,(isClosed_singularitySet w T).isOpen_compl⟩
  have hx' : x₀ ∈ U := fun h ↦ hx (hs h)
  let hU : Nonempty U := ⟨⟨x₀,hx'⟩⟩
  exact ⟨he,Subset.antisymm (hs.trans h1) h2,he.symm ▸ ha,
    weakModel_volume hp (fun x ↦ (hm x).weak) hd,U,rfl,hx',hU,
    hr U (fun _ h hpole ↦ h (h2 (h1 hpole)))⟩

end KAWA.CT
