module

public import MTest
public import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Directional tests in holomorphic coordinates

A test function supported inside a chart target weights evaluation of a
closed form on the pair `(v, iv)`. Compact support permits smooth extension
by zero on the manifold. Positivity is independent of the preferred chart.
-/

public section
noncomputable section
namespace KAWA.Mass
open Set Filter Matrix IsManifold
open scoped Topology Manifold ContDiff Distributions ComplexOrder MatrixOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

private def probeValue (e : Chart n X) (v : V) (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ)) (a : ↥(closedForms n X)) :
    X → ℝ :=
  e.val.source.indicator fun x ↦ φ (e.val x) * a.val e (e.val x) ![v, Complex.I • v]

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]

private theorem probeValue_smooth (e : Chart n X) (v : V) (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ))
    (a : ↥(closedForms n X)) : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (probeValue e v φ a) := by
  let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
  intro x
  by_cases hx : x ∈ e.val.source
  · have ha : ContDiffAt ℝ ∞ (fun z ↦ a.val e z ![v, Complex.I • v]) (e.val x) :=
      (ContinuousAlternatingMap.apply ℝ V ℝ ![v, Complex.I • v]).contDiff.contDiffAt.comp _
        (a.property.2.1 e _ (e.val.map_source hx)).1
    have he := subset_maximalAtlas (I := 𝓘(ℝ, V)) (n := ∞) e.property
    have hd := contMDiffAt_iff_contDiffAt.mpr (φ.contDiff.contDiffAt.mul ha)
    apply (hd.comp x (contMDiffAt_of_mem_maximalAtlas he hx)).congr_of_eventuallyEq
    exact (e.val.open_source.eventually_mem hx).mono fun _ hy ↦ indicator_of_mem hy _
  · have hs : tsupport φ ⊆ e.val.target := φ.tsupport_subset
    have hc : IsClosed (e.val.symm '' tsupport φ) :=
      (φ.hasCompactSupport.image_of_continuousOn (e.val.continuousOn_symm.mono hs)).isClosed
    have hn : x ∉ e.val.symm '' tsupport φ := by
      rintro ⟨z, hz, rfl⟩
      exact hx (e.val.map_target (hs hz))
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hc.isOpen_compl.mem_nhds hn] with y hy
    by_cases h : y ∈ e.val.source
    · have hm : e.val y ∉ tsupport φ := fun hz ↦ hy ⟨_, hz, e.val.left_inv h⟩
      rw [probeValue, indicator_of_mem h, image_eq_zero_of_notMem_tsupport hm, zero_mul]
    · exact indicator_of_notMem h _

/-- Contract in the fixed chart direction and extend by zero outside the chart. -/
def probe (e : Chart n X) (v : V) : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ) →ₗ[ℝ] Test n X where
  toFun φ :=
    { toFun := fun a ↦ ⟨probeValue e v φ a, probeValue_smooth e v φ a⟩
      map_add' := by
        intro a b
        refine ContMDiffMap.ext fun x ↦ ?_
        change probeValue e v φ (a + b) x = probeValue e v φ a x + probeValue e v φ b x
        by_cases h : x ∈ e.val.source
        · simp only [probeValue, indicator_of_mem h, Submodule.coe_add, Pi.add_apply,
            ContinuousAlternatingMap.add_apply, mul_add]
        · simp only [probeValue, indicator_of_notMem h, add_zero]
      map_smul' := by
        intro c a
        refine ContMDiffMap.ext fun x ↦ ?_
        change probeValue e v φ (c • a) x = c * probeValue e v φ a x
        by_cases h : x ∈ e.val.source
        · simp only [probeValue, indicator_of_mem h, Submodule.coe_smul, Pi.smul_apply,
            ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_left_comm]
        · simp only [probeValue, indicator_of_notMem h, mul_zero] }
  map_add' φ ψ := by
    refine LinearMap.ext fun a ↦ ContMDiffMap.ext fun x ↦ ?_
    change probeValue e v (φ + ψ) a x = probeValue e v φ a x + probeValue e v ψ a x
    by_cases h : x ∈ e.val.source
    · simp only [probeValue, indicator_of_mem h, FunLike.coe_add, Pi.add_apply, add_mul]
    · simp only [probeValue, indicator_of_notMem h, add_zero]
  map_smul' c φ := by
    refine LinearMap.ext fun a ↦ ContMDiffMap.ext fun x ↦ ?_
    change probeValue e v (c • φ) a x = c * probeValue e v φ a x
    by_cases h : x ∈ e.val.source
    · simp only [probeValue, indicator_of_mem h, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    · simp only [probeValue, indicator_of_notMem h, mul_zero]

theorem probe_apply (e : Chart n X) (v : V) (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ))
    (a : ↥(closedForms n X)) {x : X} (hx : x ∈ e.val.source) :
    probe e v φ a x = φ (e.val x) * a.val e (e.val x) ![v, Complex.I • v] := by
  change probeValue e v φ a x = _
  rw [probeValue, indicator_of_mem hx]

theorem probe_eq_zero (e : Chart n X) (v : V) (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ))
    (a : ↥(closedForms n X)) {x : X} (hx : x ∉ e.val.source) :
    probe e v φ a x = 0 := by
  change probeValue e v φ a x = _
  rw [probeValue, indicator_of_notMem hx]

theorem probe_apply_symm (e : Chart n X) (v : V) (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ))
    (a : ↥(closedForms n X)) {z : V} (hz : z ∈ e.val.target) :
    probe e v φ a (e.val.symm z) = φ z * a.val e z ![v, Complex.I • v] := by
  rw [probe_apply e v φ a (e.val.map_target hz), e.val.right_inv hz]

/-- Local semipositivity at the point suffices for the cone condition. -/
theorem probe_pos (e : Chart n X) (v : V) (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ)) (hφ : ∀ z, 0 ≤ φ z) :
    probe e v φ ∈ tests n X := by
  intro x a ha
  by_cases hx : x ∈ e.val.source
  · rw [probe_apply e v φ a hx]
    apply mul_nonneg (hφ _)
    let f := achart V x
    have hf : e.val.symm (e.val x) ∈ f.val.source := by
      rw [e.val.left_inv hx]
      exact mem_chart_source _ _
    have hmat : (metricMatrix a e (e.val x)).PosSemidef := by
      rw [metricMatrix_change a e f (e.val.map_source hx) hf, e.val.left_inv hx]
      exact ha.conjTranspose_mul_mul_same _
    rw [metricMatrix_eval a e (e.val.map_source hx), mulVec_smul, dotProduct_smul,
      smul_eq_mul, Complex.I_mul_im]
    exact mul_nonneg zero_le_two (Complex.nonneg_iff.mp (hmat.dotProduct_mulVec_nonneg v)).1
  · exact (probe_eq_zero e v φ a hx).ge

end KAWA.Mass
