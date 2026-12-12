module

public import KawaQin.Scalar
import DifferentialGeometry.Geometry.Operator.Laplacian.Basic
import DifferentialGeometry.Analysis.Elliptic.Poisson
import all LeanWorkspace.KAWA.ComponentPotential
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic.Linarith

/-!
# Componentwise constant trace representatives for KAWA §6

The trace of a closed real (1,1)-form need not have mean zero. Subtract
its mean separately on each connected component, solve the scalar equation
there, and glue the smooth potentials on the disjoint open components.
-/

public section
namespace KAWA

open Filter Set IsManifold TopologicalSpace
open scoped Topology ContDiff Manifold

universe u
local notation "V(" m ")" => (Fin m → ℂ)

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w : ↥(closedForms n X)}

/-- Pull back a constant-trace representative through an open inclusion.
Both smoothness and the trace equation only depend on the local germ. -/
private theorem component_trace_germ (hw : IsKahler w) (a : ↥(closedForms n X))
    {U : Opens X} [Nonempty U] [CompactSpace U]
    (hw' : IsKahler (⟨_, restrictedClosed w⟩ : ↥(closedForms n U)))
    (φ : C^∞⟮𝓘(ℝ, V(n)), U; ℝ⟯) {c : ℝ}
    (hφ : ∀ x : U,
      metricTrace hw' (⟨_, restrictedClosed a⟩ - ddC n U φ) x = c) :
    ∃ F : X → ℝ, ∀ x ∈ U, ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ F x ∧
      ∀ u : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯, ⇑u =ᶠ[𝓝 x] F → metricTrace hw (a - ddC n X u) x = c := by
  let F : X → ℝ := Function.extend (Subtype.val : U → X) φ (fun _ ↦ 0)
  refine ⟨F, ?_⟩
  intro x hx
  let y : U := ⟨x,hx⟩
  let e := achart V(n) y
  let f := ambientChart e
  let z := e.val y
  have hy : y ∈ e.val.source := mem_chart_source _ _
  have hz : z ∈ e.val.target := e.val.map_source hy
  have hfz : z ∈ f.val.target := ambientChart_target e hz
  have hfx : f.val.symm z = x := by
    rw [← ambientChart_inv e hz, show e.val.symm z = y from e.val.left_inv hy]
  have hxs : x ∈ f.val.source := hfx ▸ f.val.map_target hfz
  have he : F ∘ f.val.symm =ᶠ[𝓝 z] φ ∘ e.val.symm := by
    filter_upwards [e.val.open_target.eventually_mem hz] with p hp
    rw [Function.comp_apply, Function.comp_apply, ← ambientChart_inv e hp]
    exact Subtype.val_injective.extend_apply φ (fun _ ↦ 0) _
  constructor
  · let : IsManifold 𝓘(ℝ, V(n)) ∞ X := real_smooth_manifold
    have hf := subset_maximalAtlas (I := 𝓘(ℝ, V(n))) (n := ∞) f.property
    have hs := (smooth_in_chart φ e hz).congr_of_eventuallyEq he
    have hz' : z = f.val x := ambientChart_apply e y
    rw [hz'] at hs
    have hc := contMDiffAt_iff_contDiffAt.mpr hs
    apply (hc.comp x (contMDiffAt_of_mem_maximalAtlas hf hxs)).congr_of_eventuallyEq
    filter_upwards [f.val.open_source.eventually_mem hxs] with p hp
    simp only [Function.comp_apply, f.val.left_inv hp]
  · intro u hu
    have hg : u ∘ f.val.symm =ᶠ[𝓝 z] φ ∘ e.val.symm := by
      have ht := (f.val.continuousAt_symm hfz).tendsto
      rw [hfx] at ht
      exact (hu.comp_tendsto ht).trans he
    have hd : (ddC n X u).val f z = (ddC n U φ).val e z := by
      rw [ddC_apply u f hfz, ddC_apply φ e hz]
      exact ((hg.fderiv (𝕜 := ℝ)).fun_comp (dC (Fin n))).extDeriv_eq
    apply Complex.ofReal_injective
    have ht := metricTrace_apply hw (a - ddC n X u) f hfz
    rw [hfx] at ht
    have ht' := metricTrace_apply hw' (⟨_, restrictedClosed a⟩ - ddC n U φ) e hz
    rw [hφ] at ht'
    rw [ht, ht']
    simp only [metricMatrix, Submodule.coe_sub, Pi.sub_apply, hd, f,
      (restrictedData_eq w.val e hz).eq_of_nhds, (restrictedData_eq a.val e hz).eq_of_nhds]

private theorem component_trace_glue
    (h : ∀ (Y : Type u) [TopologicalSpace Y] [ChartedSpace V(n) Y]
      [IsManifold 𝓘(ℂ, V(n)) ω Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y],
      ∀ (w' a' : ↥(closedForms n Y)) (hw' : IsKahler w'),
        ∃ φ : C^∞⟮𝓘(ℝ, V(n)), Y; ℝ⟯, ∃ c : ℝ, ∀ y : Y,
          metricTrace hw' (a' - ddC n Y φ) y = c)
    (hw : IsKahler w) (a : ↥(closedForms n X)) :
    ∃ u : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯, ∀ x : X, ∃ c : ℝ, ∀ y ∈ connectedComponent x,
      metricTrace hw (a - ddC n X u) y = c := by
  let : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace V(n) X
  let ι := {s : Set X // IsClopen s ∧ IsConnected s}
  let C : X → ι := fun x ↦ ⟨connectedComponent x,
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩, isConnected_connectedComponent⟩
  have hlocal (s : ι) : ∃ (F : X → ℝ) (c : ℝ), ∀ x ∈ s.val,
      ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ F x ∧ ∀ u : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯,
        ⇑u =ᶠ[𝓝 x] F → metricTrace hw (a - ddC n X u) x = c := by
    let U : Opens X := ⟨s.val, s.property.1.isOpen⟩
    let : CompactSpace U := isCompact_iff_compactSpace.mp s.property.1.isClosed.isCompact
    let : ConnectedSpace U := isConnected_iff_connectedSpace.mp s.property.2
    have hw' : IsKahler (⟨_, restrictedClosed w⟩ : ↥(closedForms n U)) := by
      intro e z hz v hv
      change 0 < restrictedData w.val e z _
      rw [(restrictedData_eq w.val e hz).eq_of_nhds]
      exact hw _ _ (ambientChart_target e hz) v hv
    obtain ⟨φ,c,hφ⟩ := h U _ ⟨_, restrictedClosed a⟩ hw'
    obtain ⟨F,hF⟩ := component_trace_germ hw a hw' φ hφ
    exact ⟨F,c,hF⟩
  choose F c hF using hlocal
  let G := fun x ↦ F (C x) x
  have hG (x : X) : G =ᶠ[𝓝 x] F (C x) := by
    filter_upwards [isOpen_connectedComponent.mem_nhds (x := x) mem_connectedComponent] with y hy
    exact congrArg (fun i ↦ F i y) (show C y = C x from Subtype.ext (connectedComponent_eq hy).symm)
  let u : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯ := ⟨G, fun x ↦
    (hF (C x) x mem_connectedComponent).1.congr_of_eventuallyEq (hG x)⟩
  refine ⟨u, fun x ↦ ⟨c (C x), ?_⟩⟩
  intro y hy
  have he : C y = C x := Subtype.ext (connectedComponent_eq hy).symm
  rw [← he]
  exact (hF (C y) y mem_connectedComponent).2 u (hG y)

section Connected
open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Operator
attribute [local instance] realEuclideanModel_manifold
local notation "J" => realEuclideanModel n
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- The Poisson right hand side must be centered on the component on
which the equation is solved. Its factor of two comes from the conversion
between the Riemannian and complex Laplacians. -/
private theorem exists_centered_trace [ConnectedSpace X] (hw : IsKahler w)
    (a : ↥(closedForms n X)) :
    ∃ c : ℝ, (∫ x, smoothRealModelEquiv
      ((2 : ℝ) • (metricTrace hw a - ContMDiffMap.const c)) x
      ∂(riemannianVolumeMeasure J X (realMetric hw))) = 0 := by
  let μ := riemannianVolumeMeasure J X (realMetric hw)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  have hm : μ.real univ ≠ 0 :=
    (ENNReal.toReal_pos (isOpen_univ.measure_ne_zero μ univ_nonempty) (measure_ne_top _ _)).ne'
  let f := metricTrace hw a
  have hf : Integrable f μ :=
    f.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let c := (∫ x, f x ∂μ) / μ.real univ
  refine ⟨c, ?_⟩
  change (∫ x, (2 : ℝ) * (f x - c) ∂μ) = 0
  rw [integral_const_mul, integral_sub hf (integrable_const c), integral_const, smul_eq_mul,
    mul_comm _ c, show c * μ.real univ = (∫ x, f x ∂μ) from div_mul_cancel₀ _ hm, sub_self, mul_zero]

private theorem constant_trace_of_poisson (hw : IsKahler w) (a : ↥(closedForms n X))
    (c : ℝ) (u : C^∞⟮J, X; ℝ⟯)
    (hu : ∀ x : X, ΔG (realMetric hw) u x =
      smoothRealModelEquiv ((2 : ℝ) • (metricTrace hw a - ContMDiffMap.const c)) x) :
    ∀ x : X, metricTrace hw (a - ddC n X (smoothRealModelEquiv.symm u)) x = c := by
  obtain ⟨v, rfl⟩ := smoothRealModelEquiv.surjective u
  intro x
  have he := hu x
  rw [Δ_g_def, divergenceG_gradG_eq_twice_complexLaplacian, complexLaplacian_eq_trace] at he
  change 2 * metricTrace hw (ddC n X v) x = 2 * (metricTrace hw a x - c) at he
  rw [Equiv.symm_apply_apply, map_sub (metricTrace hw) a (ddC n X v)]
  change metricTrace hw a x - metricTrace hw (ddC n X v) x = c
  linarith

private theorem exists_constant_trace_connected [ConnectedSpace X]
    (hw : IsKahler w) (a : ↥(closedForms n X)) :
    ∃ φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯, ∃ c : ℝ, ∀ x : X,
      metricTrace hw (a - ddC n X φ) x = c := by
  by_cases hn : n = 0
  · subst n
    refine ⟨0, 0, fun x ↦ ?_⟩
    let e := achart (Fin 0 → ℂ) x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have h := metricTrace_apply hw (a - ddC 0 X 0) e (e.val.map_source hx)
    rw [e.val.left_inv hx, Matrix.trace, Finset.sum_of_isEmpty] at h
    exact Complex.ofReal_injective (h.trans Complex.ofReal_zero.symm)
  let : NeZero n := ⟨hn⟩
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℂ (Fin n))) :=
    realEuclideanModel_finrank_ne_zero n
  obtain ⟨c, hc⟩ := exists_centered_trace hw a
  obtain ⟨u, ⟨_, hu⟩, _⟩ :=
    DifferentialGeometry.Analysis.Elliptic.Poisson.existsUnique_meanZero_smooth_poisson
      (I := J) (realMetric hw) _ hc
  exact ⟨smoothRealModelEquiv.symm u, c, constant_trace_of_poisson hw a c u hu⟩

end Connected

/-- Every real closed (1,1)-form on a compact Kähler manifold has a
cohomologous representative with trace constant on each connected component.
The potentials combine into a single smooth function on the whole manifold. -/
theorem exists_componentwise_constant_trace (hw : IsKahler w) (a : ↥(closedForms n X)) :
    ∃ u : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯, ∀ x : X, ∃ c : ℝ, ∀ y ∈ connectedComponent x,
      metricTrace hw (a - ddC n X u) y = c := by
  apply component_trace_glue _ hw a
  intro Y _ _ _ _ _ _ w' a' hw'
  exact exists_constant_trace_connected hw' a'

end KAWA
