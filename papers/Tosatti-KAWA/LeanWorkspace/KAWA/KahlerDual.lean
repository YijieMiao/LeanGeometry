module

public import LeanWorkspace.KAWA.Cartan
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The vector field dual to a one-form by contraction, KAWA §2.1

For every real one-form β and every Kähler form ω we solve ιᵤω = β
pointwise. The representatives are smooth on the coordinate domains and
transform by the differential of the chart transition.
-/

public section
namespace KAWA

open ContinuousAlternatingMap Filter
open scoped Topology Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

private theorem one_form_finrank :
    Module.finrank ℝ V = Module.finrank ℝ (V [⋀^Fin 1]→L[ℝ] ℝ) := by
  let e : (V →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (V [⋀^Fin 1]→L[ℝ] ℝ) :=
    ofSubsingletonLIE (0 : Fin 1)
  let f : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  rw [← e.toLinearEquiv.finrank_eq, ← f.finrank_eq]
  exact Subspace.dual_finrank_eq.symm

variable [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {w : ↥(closedForms n X)}

/-- Positivity makes contraction with the Kähler form invertible. -/
theorem kahler_contraction_invertible (hw : IsKahler w) (e : Chart n X) {z : V}
    (hz : z ∈ e.val.target) : (w.val e z).curryLeft.IsInvertible := by
  let L := (w.val e z).curryLeft
  have hi : Function.Injective L.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro u hu
    by_contra h
    have h0 : w.val e z ![u, Complex.I • u] = 0 :=
      DFunLike.congr_fun hu ![Complex.I • u]
    exact (hw e z hz u h).ne' h0
  let e₁ : (V →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (V [⋀^Fin 1]→L[ℝ] ℝ) :=
    ofSubsingletonLIE (0 : Fin 1)
  let : FiniteDimensional ℝ (V [⋀^Fin 1]→L[ℝ] ℝ) :=
    Module.Finite.equiv e₁.toLinearEquiv
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (one_form_finrank (n := n))).mp hi
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv, rfl⟩

/-- The vector field determined by ιᵤω = β in each chart. -/
@[expose] noncomputable def kahlerDual (_hw : IsKahler w) (b : ↥(smoothOneForms n X))
    (e : Chart n X) (z : V) : V :=
  (w.val e z).curryLeft.inverse (b.val e z)

theorem kahlerDual_contraction (hw : IsKahler w) (b : ↥(smoothOneForms n X))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    (w.val e z).curryLeft (kahlerDual hw b e z) = b.val e z :=
  (kahler_contraction_invertible hw e hz).self_apply_inverse _

theorem kahlerDual_unique (hw : IsKahler w) (b : ↥(smoothOneForms n X))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) {u : V}
    (hu : (w.val e z).curryLeft u = b.val e z) : u = kahlerDual hw b e z :=
  (kahler_contraction_invertible hw e hz).injective
    (hu.trans (kahlerDual_contraction hw b e hz).symm)

private theorem contDiff_inverse_contraction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {z : E}
    {A : E → E [⋀^Fin 2]→L[ℝ] ℝ} {B : E → E [⋀^Fin 1]→L[ℝ] ℝ}
    (hA : ContDiffAt ℝ ∞ A z) (hB : ContDiffAt ℝ ∞ B z)
    (hi : (A z).curryLeft.IsInvertible) :
    ContDiffAt ℝ ∞ (fun y ↦ (A y).curryLeft.inverse (B y)) z := by
  have hC : ContDiff ℝ ∞ (fun a : E [⋀^Fin 2]→L[ℝ] ℝ ↦ a.curryLeft) :=
    LinearIsometry.contDiff (𝕜 := ℝ) (E := E [⋀^Fin 2]→L[ℝ] ℝ)
      (F := E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ) (curryLeftLI (n := 1))
  have hd := hC.contDiffAt.comp z hA
  exact (hi.contDiffAt_map_inverse.comp z hd).clm_apply hB

theorem kahlerDual_smooth (hw : IsKahler w) (b : ↥(smoothOneForms n X))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    ContDiffAt ℝ ∞ (kahlerDual hw b e) z := by
  exact contDiff_inverse_contraction (w.property.2.1 e z hz).1 (b.property.2.1 e z hz)
    (kahler_contraction_invertible hw e hz)

/-- Compatibility on every overlap, using the full holomorphic derivative. -/
theorem kahlerDual_change (hw : IsKahler w) (b : ↥(smoothOneForms n X))
    (e f : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hx : e.val.symm z ∈ f.val.source) :
    fderiv ℂ (f.val ∘ e.val.symm) z (kahlerDual hw b e z) =
      kahlerDual hw b f (f.val (e.val.symm z)) := by
  apply kahlerDual_unique hw b f (f.val.map_source hx)
  have hi := chartTransition_invertible e f (e.val.symm z) (e.val.map_target hz) hx
  rw [e.val.right_inv hz] at hi
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  obtain ⟨p, hp⟩ := hi.surjective (v 0)
  have hv : fderiv ℂ (f.val ∘ e.val.symm) z ∘ ![p] = v := by
    funext i
    fin_cases i
    exact hp
  have h : w.val e z ![kahlerDual hw b e z, p] = b.val e z ![p] :=
    DFunLike.congr_fun (kahlerDual_contraction hw b e hz) ![p]
  rw [w.property.2.2 e f z hz hx, b.property.2.2 e f z hz hx, hv, hp] at h
  have hsing : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  conv_lhs => rw [hsing]
  exact h

/-- Cartan's formula with the vector field obtained from the primitive itself. -/
theorem kahlerDual_cartan (hw : IsKahler w) (b : ↥(smoothOneForms n X))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (v p : V) :
    extDeriv (b.val e) z ![v, p] =
      fderiv ℝ (w.val e) z (kahlerDual hw b e z) ![v, p] +
      w.val e z ![fderiv ℝ (kahlerDual hw b e) z v, p] +
      w.val e z ![v, fderiv ℝ (kahlerDual hw b e) z p] := by
  refine chart_cartan_identity w b e hz ((kahlerDual_smooth hw b e hz).differentiableAt
    (by simp)) ?_ v p
  filter_upwards [e.val.open_target.mem_nhds hz] with y hy
  exact (kahlerDual_contraction hw b e hy).symm

/-- For g(u,v) = ω(u,iv), contraction with dᶜφ gives half the real
gradient. The factor two follows from the convention of the lecture notes. -/
theorem kahlerDual_globalDC (hw : IsKahler w) (φ : C^∞⟮𝓘(ℝ, V), X; ℝ⟯)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (v : V) :
    2 * w.val e z ![kahlerDual hw (globalDC n X φ) e z, Complex.I • v] =
      fderiv ℝ (φ ∘ e.val.symm) z v := by
  have h : w.val e z ![kahlerDual hw (globalDC n X φ) e z, Complex.I • v] =
      (globalDC n X φ).val e z ![Complex.I • v] :=
    DFunLike.congr_fun (kahlerDual_contraction hw (globalDC n X φ) e hz) ![Complex.I • v]
  rw [h, globalDC_apply φ e hz, Matrix.cons_val_zero, smul_smul, Complex.I_mul_I,
    neg_one_smul, map_neg]
  linarith

end KAWA
