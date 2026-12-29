module

public import ProductAtlas
public import LeanGeometry.Geometry.Kahler.KahlerClass
public import LeanGeometry.Geometry.Kahler.MetricDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Detecting the quadrant in the product of two projective lines

At a maximum of a global potential, any representative of a Kähler class
takes strictly positive values on every complex coordinate line. This tests
the signs of both coefficients without needing an integral on either fibre.
-/

public section
noncomputable section
namespace KAWA
open Set
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000

theorem exists_positive_diagonal {n : ℕ} {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [Nonempty X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {w : ↥(closedForms n X)} (h : classOf n X w ∈ kahlerCone n X) :
    ∃ (e : Chart n X) (z : Fin n → ℂ), z ∈ e.val.target ∧
      ∀ i : Fin n, 0 < (metricMatrix w e z i i).re := by
  obtain ⟨φ,hφ⟩ := (mem_kahlerCone_iff n X w).mp h
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    φ.contMDiff.continuous.continuousOn
  let e := achart (Fin n → ℂ) x
  have hz := e.val.map_source (show x ∈ e.val.source from mem_chart_source _ _)
  refine ⟨e,e.val x,hz,?_⟩
  intro i
  let v : Fin n → ℂ := Pi.single i 1
  have hv : v ≠ 0 := by
    intro he
    have h := congrFun he i
    simp [v] at h
  have hneg : (ddC n X φ).val e (e.val x) ![v,Complex.I • v] ≤ 0 := by
    rw [ddC_apply φ e hz]
    exact (smooth_maximum φ.contMDiff (hx.isLocalMax Filter.univ_mem)).2.1 v
  have hp : 0 < w.val e (e.val x) ![v,Complex.I • v] +
      (ddC n X φ).val e (e.val x) ![v,Complex.I • v] :=
    hφ e (e.val x) hz v hv
  have hpos : 0 < w.val e (e.val x) ![v,Complex.I • v] :=
    hp.trans_le (add_le_of_nonpos_right hneg)
  simpa [metricMatrix, v] using div_pos hpos (show (0:ℝ) < 2 by norm_num)

namespace SphereProduct
local notation "S" => (OnePoint ℂ × OnePoint ℂ)

/-- Positivity of the two coefficients follows from the diagonal entries
of a single representative of this class. -/
theorem positive_coefficients (w : ↥(closedForms 2 S)) (r s : ℝ)
    (hm : ∀ (e : Chart 2 S) (z : Fin 2 → ℂ),
      metricMatrix w e z = Matrix.diagonal
        (fun i ↦ ((![r,s] i * (1 + ‖z i‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ)))
    (h : classOf 2 S w ∈ kahlerCone 2 S) : 0 < r ∧ 0 < s := by
  obtain ⟨e,z,_,hz⟩ := exists_positive_diagonal h
  have hpos (i : Fin 2) : 0 < ![r,s] i := by
    have hi := hz i
    rw [hm, Matrix.diagonal_apply_eq, Complex.ofReal_re] at hi
    exact pos_of_mul_pos_left hi (sq_nonneg _)
  exact ⟨hpos 0,hpos 1⟩

/-- A linear relation inside a two-dimensional quadrant can be translated
and rescaled to its boundary while preserving the class of the interior base point. -/
theorem quadrant_independent (a b : H11 2 S)
    (h : ∀ r s : ℝ, r • a + s • b ∈ kahlerCone 2 S ↔ 0 < r ∧ 0 < s)
    (r s : ℝ) : r • a + s • b = 0 ↔ r = 0 ∧ s = 0 := by
  constructor
  · intro he
    have hp (t : ℝ) : 0 < 1 + t * r ∧ 0 < 1 + t * s := by
      apply (h _ _).mp
      have hm := (h 1 1).mpr ⟨one_pos,one_pos⟩
      rw [add_smul,add_smul,mul_smul,mul_smul,add_add_add_comm,
        ← smul_add t,he,smul_zero,add_zero]
      exact hm
    constructor
    · by_contra hr
      have hc := (hp (-r⁻¹)).1
      rw [neg_mul,inv_mul_cancel₀ hr,add_neg_cancel] at hc
      exact lt_irrefl _ hc
    · by_contra hs
      have hc := (hp (-s⁻¹)).2
      rw [neg_mul,inv_mul_cancel₀ hs,add_neg_cancel] at hc
      exact lt_irrefl _ hc
  rintro ⟨rfl,rfl⟩
  simp

end SphereProduct
end KAWA
