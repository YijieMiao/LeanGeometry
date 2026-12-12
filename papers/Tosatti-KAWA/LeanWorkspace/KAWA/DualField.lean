module

public import LeanWorkspace.KAWA.RealModel
public import LeanWorkspace.KAWA.KahlerDual
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# The global smooth vector field defined by contraction, KAWA §2.1

A tangent vector at x is represented in the preferred chart at x. Transport
to an arbitrary chart by the tangent bundle coordinate change recovers the
vector solving ιᵤω = β in that chart.
-/

public section
namespace KAWA

open Bundle Filter IsManifold
open scoped Manifold ContDiff Topology

noncomputable section
attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n

/-- In the new model, tangent coordinate changes are the complex derivatives
of the original transitions transported along the real linear equivalence. -/
theorem realEuclideanModel_coordChange (e f : Chart n X) {x : X}
    (he : x ∈ e.val.source) (hf : x ∈ f.val.source) (v : V) :
    (tangentBundleCore J X).coordChange e f x (euclideanModelEquiv n v) =
      euclideanModelEquiv n (fderiv ℂ (f.val ∘ e.val.symm) (e.val x) v) := by
  let q := euclideanModelEquiv n
  let F := f.val ∘ e.val.symm
  have hF : DifferentiableAt ℂ F (e.val x) :=
    (chart_change_contDiffAt e f (e.val.map_source he) (by rwa [e.val.left_inv he])).differentiableAt
      (by simp)
  rw [tangentBundleCore_coordChange, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  change fderiv ℝ ((q ∘ F) ∘ q.symm) (q (e.val x)) (q v) = _
  rw [q.symm.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, q.symm_apply_apply, q.symm_apply_apply]
  rw [(q.hasFDerivAt.comp _ (hF.hasFDerivAt.restrictScalars ℝ)).fderiv]
  rfl

variable [CompactSpace X] [T2Space X] {w : ↥(closedForms n X)}

private def rawDualField (hw : IsKahler w) (b : ↥(smoothOneForms n X)) (x : X) :
    TangentSpace J x :=
  euclideanModelEquiv n (kahlerDual hw b (achart V x) (chartAt V x x))

private theorem rawDualField_chart (hw : IsKahler w) (b : ↥(smoothOneForms n X))
    (e : Chart n X) {x : X} (hx : x ∈ e.val.source) :
    ((tangentBundleCore J X).localTriv e ⟨x, rawDualField hw b x⟩).2 =
      euclideanModelEquiv n (kahlerDual hw b e (e.val x)) := by
  let a := achart V x
  have ha : x ∈ a.val.source := mem_chart_source V x
  change (tangentBundleCore J X).coordChange a e x
    (euclideanModelEquiv n (kahlerDual hw b a (a.val x))) = _
  rw [realEuclideanModel_coordChange a e ha hx,
    kahlerDual_change hw b a e (a.val.map_source ha) (by rwa [a.val.left_inv ha]),
    a.val.left_inv ha]

/-- The smooth global vector field with contraction β against ω. -/
def kahlerDualField (hw : IsKahler w) (b : ↥(smoothOneForms n X)) :
    Cₛ^∞⟮J; E, (TangentSpace J : X → Type _)⟯ where
  toFun := rawDualField hw b
  contMDiff_toFun := by
    intro x
    rw [contMDiffAt_section_iff]
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source V x
    have hc : ContMDiffAt J 𝓘(ℝ, V) ∞ e.val x := by
      rw [realEuclideanModel, ContinuousLinearEquiv.contMDiffAt_transContinuousLinearEquiv_left]
      let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
      exact contMDiffAt_of_mem_maximalAtlas (subset_maximalAtlas e.property) hx
    have hd : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞
        (euclideanModelEquiv n ∘ kahlerDual hw b e) (e.val x) :=
      contMDiffAt_iff_contDiffAt.mpr ((euclideanModelEquiv n).contDiff.contDiffAt.comp _
        (kahlerDual_smooth hw b e (e.val.map_source hx)))
    apply (hd.comp x hc).congr_of_eventuallyEq
    filter_upwards [e.val.open_source.mem_nhds hx] with y hy
    exact rawDualField_chart hw b e hy

/-- Arbitrary atlas charts recover the original field by tangent trivialization. -/
theorem kahlerDualField_chart (hw : IsKahler w) (b : ↥(smoothOneForms n X))
    (e : Chart n X) {x : X} (hx : x ∈ e.val.source) :
    ((tangentBundleCore J X).localTriv e ⟨x, kahlerDualField hw b x⟩).2 =
      euclideanModelEquiv n (kahlerDual hw b e (e.val x)) :=
  rawDualField_chart hw b e hx

/-- The expression in the preferred trivialization used by the Riemannian divergence. -/
theorem kahlerDualField_trivializationAt (hw : IsKahler w) (b : ↥(smoothOneForms n X))
    (a : X) {x : X} (hx : x ∈ (chartAt V a).source) :
    (trivializationAt E (TangentSpace J) a ⟨x, kahlerDualField hw b x⟩).2 =
      euclideanModelEquiv n (kahlerDual hw b (achart V a) (chartAt V a x)) :=
  kahlerDualField_chart hw b (achart V a) hx

/-- Germ in Euclidean coordinates. The equality on an open neighbourhood
permits taking derivatives in the divergence formula. -/
theorem kahlerDualField_model_germ (hw : IsKahler w) (b : ↥(smoothOneForms n X))
    (a : X) {z : V} (hz : z ∈ (chartAt V a).target) :
    (fun y : E ↦ (trivializationAt E (TangentSpace J) a
      ⟨(extChartAt J a).symm y, kahlerDualField hw b ((extChartAt J a).symm y)⟩).2)
    =ᶠ[𝓝 (euclideanModelEquiv n z)]
      euclideanModelEquiv n ∘ kahlerDual hw b (achart V a) ∘ (euclideanModelEquiv n).symm := by
  let q := euclideanModelEquiv n
  have ht : ∀ᶠ y in 𝓝 (q z), q.symm y ∈ (chartAt V a).target :=
    q.symm.continuous.continuousAt.eventually
      ((chartAt V a).open_target.eventually_mem (by rwa [q.symm_apply_apply]))
  filter_upwards [ht] with y hy
  have h := kahlerDualField_trivializationAt hw b a ((chartAt V a).map_target hy)
  rw [(chartAt V a).right_inv hy] at h
  exact h

end
end KAWA
