module

public import LeanWorkspace.KAWA.EndpointApprox
public import LeanWorkspace.KAWA.FlowMaximal
import Mathlib.Tactic.Ring

/-! # KAWA (4.1) and Lemma 4.6 directly in terms of the scalar unknown -/

public section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise
local notation "V(" m ")" => (Fin m → ℂ)
local notation "M(" m ")" => Matrix (Fin m) (Fin m) ℂ
local notation "B(" m ")" => V(m) →L[ℝ] V(m) →L[ℝ] ℝ
/-- The complex Hessian is a real linear function of the real Hessian. -/
private noncomputable def leviOperator (n : ℕ) : (B(n)) →L[ℝ] M(n) :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := B(n)) (F' := M(n)) {
    toFun := leviMatrix
    map_add' := by
      intro a b
      refine Matrix.ext fun i j ↦ ?_
      apply Complex.ext <;>
        simp only [leviMatrix, Matrix.of_apply, Matrix.add_apply, Complex.add_re, Complex.add_im,
          leviValue, _root_.add_apply] <;> ring
    map_smul' := by
      intro r a
      refine Matrix.ext fun i j ↦ ?_
      apply Complex.ext <;>
        simp only [leviMatrix, Matrix.of_apply, Matrix.smul_apply, Complex.smul_re, Complex.smul_im,
          leviValue, _root_.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring
  }

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
variable [IsManifold 𝓘(ℂ, V(n)) ω X]
variable [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯
variable {T : ℝ} {w₀ χ : ↥(closedForms n X)}

omit [T2Space X] [CompactSpace X] in
/-- Local joint extensions are inherited by the perturbed form, including at zero. -/
theorem smooth_perturbed_form {φ : ℝ → FunR} (w₀ χ : ↥(closedForms n X))
    (hf : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T) :
    SmoothMetricFamily (fun t ↦ w₀ + t • χ + ddC n X (φ t)) T := by
  intro e t z ht hz
  obtain ⟨G,hG,he⟩ := smoothMetricFamily_affine w₀ χ T e t z ht hz
  have hd := ((hf e).fderiv_space e.val.open_target).fderiv_space e.val.open_target
  have hL : ContDiff ℝ ∞ (leviOperator n) := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := B(n)) (F := M(n)) (leviOperator n)
  obtain ⟨H,hH,hh⟩ := hd.comp hL t z ht hz
  refine ⟨fun p ↦ G p + H p, hG.add hH, ?_⟩
  filter_upwards [he,hh,self_mem_nhdsWithin] with p h₁ h₂ hp
  rw [metricMatrix_add, metricMatrix_ddC _ _ hp.2, h₁, ← h₂]
  rfl

/-- Starting solely from (4.1) one obtains a metric solution. -/
theorem scalar_solution_is_flow {φ : ℝ → FunR} (hT : 0 < T) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ)
    (hf : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T) (hi : φ 0 = 0)
    (he : ∀ t ∈ Ico 0 T, IsKahler (w₀ + t • χ + ddC n X (φ t)) ∧
      ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
        (kahlerLog (w₀ + t • χ + ddC n X (φ t)) Ω x) (Ico 0 T) t) :
    IsKahlerRicciFlow w₀ (fun t ↦ w₀ + t • χ + ddC n X (φ t)) T :=
  (kahlerRicciFlow_iff_potential (smooth_perturbed_form w₀ χ hf)
    (fun t ht ↦ (he t ht).1) Ω hχ hT).mpr ⟨φ,hf,hi,fun t ht ↦ ⟨rfl,he t ht⟩⟩

theorem scalar_finite_time_upper (h₀ : IsKahler w₀) (hT : 0 < T) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℝ → FunR),
      SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T → φ 0 = 0 →
      (∀ t ∈ Ico 0 T, IsKahler (w₀ + t • χ + ddC n X (φ t)) ∧
        ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
          (kahlerLog (w₀ + t • χ + ddC n X (φ t)) Ω x) (Ico 0 T) t) →
      ∀ t ∈ Ico 0 T, ∀ x : X,
        φ t x ≤ C ∧ derivWithin (fun s ↦ φ s x) (Ico 0 T) t ≤ C := by
  obtain ⟨C,hC,h⟩ := finite_time_upper h₀ Ω hT
  refine ⟨C,hC,?_⟩
  intro f hf hi he
  exact h _ (scalar_solution_is_flow hT Ω hχ hf hi he) f hi (fun t ht ↦ (he t ht).2)

theorem initial_finite_time_upper (h₀ : IsKahler w₀) (hpos : 0 < flowTime w₀) (hfin : flowTime w₀ ≠ ⊤) :
    let T := (flowTime w₀).toReal
    let Ω := kahlerVolume w₀ h₀
    let χ := -ricciForm w₀ h₀
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℝ → FunR),
      SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T → φ 0 = 0 →
      (∀ t ∈ Ico 0 T, IsKahler (w₀ + t • χ + ddC n X (φ t)) ∧
        ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
          (kahlerLog (w₀ + t • χ + ddC n X (φ t)) Ω x) (Ico 0 T) t) →
      ∀ t ∈ Ico 0 T, ∀ x : X,
        φ t x ≤ C ∧ derivWithin (fun s ↦ φ s x) (Ico 0 T) t ≤ C := by
  intro T Ω χ
  exact scalar_finite_time_upper h₀ (ENNReal.toReal_pos hpos.ne' hfin) Ω
    (neg_neg (ricciForm w₀ h₀)).symm

theorem scalar_lower_of_conjecture413 (h₀ : IsKahler w₀)
    (h413 : ∀ α : ↥(closedForms n X), IsNef n X (classOf n X α) →
      (∃ r : ℝ, 0 < r ∧ classOf n X α + r • firstChernClass w₀ h₀ ∈ kahlerCone n X) →
        BoundedApprox w₀ α)
    (hT : 0 < T) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ)
    (φ : ℝ → FunR) (hf : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T)
    (hi : φ 0 = 0)
    (he : ∀ t ∈ Ico 0 T, IsKahler (w₀ + t • χ + ddC n X (φ t)) ∧
      ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
        (kahlerLog (w₀ + t • χ + ddC n X (φ t)) Ω x) (Ico 0 T) t) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, ∀ x : X, -C ≤ φ t x := by
  have hw := scalar_solution_is_flow hT Ω hχ hf hi he
  obtain ⟨C,hC,h⟩ := flow_lower_of_conjecture413 h₀ h413 hT hw Ω hχ
  refine ⟨C,hC,?_⟩
  intro t ht x
  rw [flowPotential_eq_of_deriv hw.1 hw.2.2.choose Ω hi (fun s hs ↦ (he s hs).2) ht]
  exact h t ht x

end KAWA
