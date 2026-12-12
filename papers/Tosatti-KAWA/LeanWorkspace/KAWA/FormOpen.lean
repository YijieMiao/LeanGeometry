module

public import LeanWorkspace.KAWA.PositiveForms
public import LeanWorkspace.KAWA.PositiveOpen
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-! # Openness of positive closed real (1,1) forms

For a continuous alternating form in a chart, evaluation on a unit vector
and its image under the complex structure is jointly continuous in the
base point and the direction. Dependence on the form is linear.
-/

public section

namespace KAWA

open scoped ContDiff Manifold

section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "SphereV" => {v : V // v ∈ Metric.sphere (0 : V) 1}

private theorem continuous_sphere_eval (e : Chart n X) (w : ↥(closedForms n X)) :
    Continuous fun p : ↥(e.val.source) × SphereV ↦
      w.val e (e.val p.1.val) ![p.2.val, Complex.I • p.2.val] := by
  have hw : ContinuousOn (w.val e) e.val.target :=
    fun z hz ↦ (w.property.2.1 e z hz).1.continuousAt.continuousWithinAt
  have hc : ContinuousOn (w.val e ∘ e.val) e.val.source :=
    hw.comp e.val.continuousOn (fun _ hz ↦ e.val.map_source hz)
  have h : Continuous fun v : SphereV ↦ ![v.val, Complex.I • v.val] := by
    apply Continuous.matrixVecCons continuous_subtype_val
    apply Continuous.matrixVecCons _ continuous_const
    exact (continuous_const (y := Complex.I)).smul continuous_subtype_val
  exact ((continuousOn_iff_continuous_domRestrict.mp hc).comp continuous_fst).eval
    (h.comp continuous_snd)

/-- Evaluation on unit directions over one chart, as a real linear map. -/
private noncomputable def sphereEval (e : Chart n X) :
    ↥(closedForms n X) →ₗ[ℝ] C(↥(e.val.source) × SphereV, ℝ) where
  toFun w := ⟨_, continuous_sphere_eval e w⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end

/-- Strictly positive closed real (1,1) forms form an open set in the
real module topology, for every compact complex manifold. -/
theorem isOpen_IsKahler (n : ℕ) (X : Type*) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] :
    letI := moduleTopology ℝ ↥(closedForms n X)
    IsOpen {w : ↥(closedForms n X) | IsKahler w} := by
  let := moduleTopology ℝ ↥(closedForms n X)
  let U := fun e : Chart n X ↦ e.val.source
  have hU (e : Chart n X) : IsOpen (U e) := e.val.open_source
  have hcover (x : X) : ∃ e : Chart n X, x ∈ U e :=
    ⟨⟨chartAt (Fin n → ℂ) x, chart_mem_atlas _ x⟩, mem_chart_source _ x⟩
  have h := isOpen_positive_of_cover (E := ↥(closedForms n X))
    (S := ↥(Metric.sphere (0 : Fin n → ℂ) 1))
    U hU hcover (fun e ↦ sphereEval e) sphere_positive_iff_of_overlap
  convert h using 1
  ext w
  constructor
  · rintro hw e ⟨x, v⟩
    exact (isKahler_iff_sphere w).mp hw e (e.val x) (e.val.map_source x.property) v
  · intro hw
    apply (isKahler_iff_sphere w).mpr
    intro e z hz v
    have hp := hw e (⟨e.val.symm z, e.val.map_target hz⟩, v)
    change 0 < w.val e (e.val (e.val.symm z)) ![v.val, Complex.I • v.val] at hp
    rwa [e.val.right_inv hz] at hp

end KAWA
