module

public import LeanWorkspace.KAWA.RealMetric
public import LeanWorkspace.KAWA.DualField
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Real differential and contraction by dᶜ, KAWA §2.1

The factor two comes from dᶜφ(v) = −dφ(iv)/2 and the real metric
g(u,v) = ω(u,iv). The pairing is against every real tangent vector.
-/

public section
namespace KAWA
open Bundle Manifold
open scoped ContDiff Manifold
noncomputable section

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- In the preferred chart the real manifold differential is just the
coordinate derivative composed with the inverse change of model. -/
theorem smoothRealModelEquiv_mfderiv (φ : FunR) (x : X) (v : TangentSpace J x) :
    mfderiv J 𝓘(ℝ, ℝ) (smoothRealModelEquiv φ) x v =
      fderiv ℝ (φ ∘ (chartAt V x).symm) (chartAt V x x) ((euclideanModelEquiv n).symm v) := by
  have hd : MDifferentiableAt J 𝓘(ℝ, ℝ) (smoothRealModelEquiv φ) x :=
    ((smoothRealModelEquiv φ).contMDiff x).mdifferentiableAt (by simp)
  rw [mfderiv, ite_eq_left hd, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  let q := euclideanModelEquiv n
  change fderiv ℝ ((φ ∘ (chartAt V x).symm) ∘ q.symm) (q (chartAt V x x)) v = _
  rw [q.symm.comp_right_fderiv, q.symm_apply_apply]
  rfl

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X] {w : ↥(closedForms n X)}

/-- The field at a point, in the model of its own preferred chart. -/
theorem kahlerDualField_at (hw : IsKahler w) (b : ↥(smoothOneForms n X)) (x : X) :
    (euclideanModelEquiv n).symm (kahlerDualField hw b x) =
      kahlerDual hw b (achart V x) (chartAt V x x) := by
  have h := kahlerDualField_chart hw b (achart V x) (mem_chart_source V x)
  change (tangentBundleCore J X).coordChange (achart V x) (achart V x) x
    (kahlerDualField hw b x) = euclideanModelEquiv n _ at h
  apply (euclideanModelEquiv n).symm_apply_eq.mpr
  exact ((tangentBundleCore J X).coordChange_self (achart V x) x (mem_achart_source V x)
    (kahlerDualField hw b x)).symm.trans h

/-- The real gradient pairing, with no choice of local frame left over. -/
theorem realMetric_inner_dual_globalDC (hw : IsKahler w) (φ : FunR)
    (x : X) (v : TangentSpace J x) :
    (realMetric hw).inner x ((2 : ℝ) • kahlerDualField hw (globalDC n X φ) x) v =
      mfderiv J 𝓘(ℝ, ℝ) (smoothRealModelEquiv φ) x v := by
  rw [map_smul, _root_.smul_apply, smul_eq_mul, realMetric_inner, kahlerDualField_at,
    smoothRealModelEquiv_mfderiv]
  exact kahlerDual_globalDC hw φ (achart V x)
    ((chartAt V x).map_source (mem_chart_source V x)) ((euclideanModelEquiv n).symm v)

end
end KAWA
