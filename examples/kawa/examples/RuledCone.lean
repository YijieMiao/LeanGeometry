module

public import RuledBlowdown
public import RuledLevi
public import LeanGeometry.Geometry.Kahler.KahlerClass
public import LeanGeometry.Geometry.Kahler.MetricTrace
public import LeanGeometry.Geometry.Complex.ChartMaximum
import Mathlib.Tactic.Linarith

/-!
# Positivity tests on the exceptional divisor and a ruling fiber

The restriction of a global potential to a compact curve attains a
maximum. In coordinates where the curve is a coordinate line, its
Levi form is nonpositive on that tangent line at the maximum. This gives
a strictly positive coefficient for the original representative there.
-/

public section
noncomputable section
namespace KAWA.Ruled
open Set Projectivization
open scoped LinearAlgebra.Projectivization Topology Manifold ContDiff
local notation "V" => (Fin 2 → ℂ)
local notation "W" => (Fin 3 → ℂ)
local notation "Q" => ℙ ℂ (Fin 2 → ℂ)
local notation "R" => ℙ ℂ (Fin 3 → ℂ)

open Matrix Filter
set_option maxHeartbeats 900000

private theorem ddC_line_nonpos (f : V → ℝ) (z v : V)
    (hf : ContDiffAt ℝ 2 f z) (h : ∀ c : ℂ, f (z + c • v) ≤ f z) :
    extDeriv (fun y ↦ dC (Fin 2) (fderiv ℝ f y)) z ![v,Complex.I • v] ≤ 0 := by
  obtain ⟨D,hd,hd'⟩ :=
    chartHessian_directional (ι := Fin 2) (X := V) (f := f) (x := z) hf v
  have hm : IsLocalMax (fun r : ℝ ↦ f (z + r • v) + f (z + r • (Complex.I • v))) 0 := by
    change ∀ᶠ r : ℝ in 𝓝 0, f (z + r • v) + f (z + r • (Complex.I • v)) ≤
      f (z + (0 : ℝ) • v) + f (z + (0 : ℝ) • (Complex.I • v))
    simp only [zero_smul,add_zero]
    exact Eventually.of_forall fun r ↦ add_le_add (by simpa using h ↑r)
      (by simpa [mul_smul] using h (↑r * Complex.I))
  have hn : 4 * (star v ⬝ᵥ (leviMatrix (fderiv ℝ (fderiv ℝ f) z) *ᵥ v)).re ≤ 0 :=
    second_deriv_nonpos_at_local_max hd hd' hm
  rw [extDeriv_dC_apply_I hf]
  linarith only [hn]

/-- A representative of a Kähler class is strictly positive along the
chosen coordinate direction at some point of a compact coordinate curve. -/
theorem positive_on_curve (w : ↥(closedForms 2 Surface))
    (h : classOf 2 Surface w ∈ kahlerCone 2 Surface) (A : Set Surface)
    (hc : IsCompact A) (ha : A.Nonempty) (k : Fin 2) (B : Bool → Bool → V → Prop)
    (ht : ∀ x ∈ A, ∃ (i j : Bool) (z : V), B i j z ∧ (chart i j).val.symm z = x ∧
      ∀ c : ℂ, (chart i j).val.symm (z + c • Pi.single k 1) ∈ A) :
    ∃ (i j : Bool) (z : V), B i j z ∧ 0 < (metricMatrix w (chart i j) z k k).re := by
  obtain ⟨φ,hφ⟩ := (mem_kahlerCone_iff 2 Surface w).mp h
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn ha φ.contMDiff.continuous.continuousOn
  obtain ⟨i,j,z,hz,rfl,hl⟩ := ht x hx
  let e := chart i j
  have he : z ∈ e.val.target := by rw [target_eq];trivial
  let v : V := Pi.single k 1
  have hv : v ≠ 0 := by
    intro heq
    have hvk := congrFun heq k
    simp [v] at hvk
  have hneg : (ddC 2 Surface φ).val e z ![v,Complex.I • v] ≤ 0 := by
    rw [ddC_apply φ e he]
    exact ddC_line_nonpos _ _ _ ((smooth_in_chart φ e he).of_le (by simp))
      (fun c ↦ hm (hl c))
  have hp : 0 < w.val e z ![v,Complex.I • v] +
      (ddC 2 Surface φ).val e z ![v,Complex.I • v] := hφ e z he v hv
  have hpos : 0 < w.val e z ![v,Complex.I • v] :=
    hp.trans_le (add_le_of_nonpos_right hneg)
  refine ⟨i,j,z,hz,?_⟩
  simpa [metricMatrix,v,e] using div_pos hpos (show (0:ℝ) < 2 by norm_num)

theorem positive_exceptional (w : ↥(closedForms 2 Surface))
    (h : classOf 2 Surface w ∈ kahlerCone 2 Surface) :
    ∃ (i : Bool) (z : V), z 1 = 0 ∧ 0 < (metricMatrix w (chart i false) z 0 0).re := by
  let : T2Space R := projective_t2
  have hc := (isClosed_singleton.preimage continuous_blowdown (t := {center})).isCompact
  have ha : (blowdown ⁻¹' {center}).Nonempty := ⟨exceptional OnePoint.infty,rfl⟩
  suffices ∃ (i j : Bool) (z : V), (j = false ∧ z 1 = 0) ∧
      0 < (metricMatrix w (chart i j) z 0 0).re by
    obtain ⟨i,j,z,⟨rfl,hz⟩,hp⟩ := this
    exact ⟨i,z,hz,hp⟩
  apply positive_on_curve w h _ hc ha 0 (fun _ j z ↦ j = false ∧ z 1 = 0)
  intro x hx
  obtain ⟨i,j,hij⟩ := cover x
  have hj : j = false := by
    cases j
    · rfl
    obtain ⟨h₀,h₁⟩ := (center_iff (blowdown x)).mp hx
    exact False.elim (hij.2 (by cases i; exact h₀; exact h₁))
  subst j
  let z := coords i false x
  have he : (chart i false).val.symm z = x := param_coords i false x hij
  have hz := (exceptional_iff i z).mp (by rw [he];exact hx)
  refine ⟨i,false,z,⟨rfl,hz⟩,he,fun c ↦ (exceptional_iff i _).mpr ?_⟩
  simp [hz]

theorem positive_fiber (w : ↥(closedForms 2 Surface))
    (h : classOf 2 Surface w ∈ kahlerCone 2 Surface) (p : Q) :
    ∃ (i j : Bool) (z : V), base ((chart i j).val.symm z) = p ∧
      0 < (metricMatrix w (chart i j) z 1 1).re := by
  let : T2Space Q := projective_t2
  have hc := (isClosed_singleton.preimage continuous_base (t := {p})).isCompact
  have ha : (base ⁻¹' {p}).Nonempty :=
    ⟨exceptional (Sphere.projectiveHomeomorph.symm p), Sphere.projectiveHomeomorph.apply_symm_apply p⟩
  apply positive_on_curve w h _ hc ha 1 (fun i j z ↦ base ((chart i j).val.symm z) = p)
  intro x hx
  obtain ⟨i,j,hij⟩ := cover x
  let z := coords i j x
  have he : (chart i j).val.symm z = x := param_coords i j x hij
  have hb : base ((chart i j).val.symm z) = p := by rw [he];exact hx
  refine ⟨i,j,z,hb,he,?_⟩
  intro c
  change base ((chart i j).val.symm _) = p
  rw [← hb]
  simp only [chart_symm,param,base]
  congr 1
  cases i <;> simp [direction]

theorem positive_coefficients (b c : ↥(closedForms 2 Surface))
    (hb : ∀ (i j : Bool) z, metricMatrix b (chart i j) z = baseM z)
    (hc : ∀ (i j : Bool) z, metricMatrix c (chart i j) z = ambientM j z)
    (r s : ℝ) (h : classOf 2 Surface (r • b + s • c) ∈ kahlerCone 2 Surface) :
    0 < r ∧ 0 < s := by
  constructor
  · obtain ⟨i,z,hz,hp⟩ := positive_exceptional _ h
    rw [metricMatrix_add,metricMatrix_smul,metricMatrix_smul,hb,hc,baseM_eq,
      Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,ambientM_exc z hz] at hp
    simp [-Complex.ofReal_inv,-Complex.ofReal_pow,-Complex.ofReal_div] at hp
    exact pos_of_mul_pos_left hp (by positivity)
  obtain ⟨i,j,z,_,hp⟩ := positive_fiber _ h (base (exceptional OnePoint.infty))
  rw [metricMatrix_add,metricMatrix_smul,metricMatrix_smul,hb,hc,baseM_eq,
    Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,ambientM_11] at hp
  simp [-Complex.ofReal_inv,-Complex.ofReal_pow,-Complex.ofReal_div] at hp
  exact pos_of_mul_pos_left hp (div_nonneg (baseD_pos z).le (sq_nonneg _))

end KAWA.Ruled
