module

public import LeanGeometry.KahlerRicciFlow.DomainRealization
import all LeanGeometry.KahlerRicciFlow.DomainRealization
import all LeanGeometry.KahlerRicciFlow.BarrierHessian
import all LeanGeometry.Geometry.Complex.ChartHessian
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# Identifying a spatially reparametrized potential by comparison

The residual identity may be verified in just one measuring chart at each
point and time. The chart and the background matrix need no regularity
as functions of that pair. Only the two spatial derivatives of the
reparametrized potential in the chosen chart enter the argument.
-/

public section
namespace KAWA
open Set Filter Matrix
open scoped Topology ComplexOrder

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxSynthPendingDepth 3

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "J" => Icc (0 : ℝ) 1

private theorem log_residual_sub {A B C : M} {u v : ℝ}
    (ha : A.PosDef) (hb : B.PosDef) (hc : C.PosDef)
    (he : v - Real.log (B.det.re / A.det.re) = u - Real.log (C.det.re / A.det.re)) :
    v - u = Real.log (B.det.re / C.det.re) := by
  have a := (Complex.pos_iff.mp ha.det_pos).1.ne'
  have b := (Complex.pos_iff.mp hb.det_pos).1.ne'
  have c := (Complex.pos_iff.mp hc.det_pos).1.ne'
  rw [Real.log_div b a, Real.log_div c a] at he
  rw [Real.log_div b c]
  linarith only [he]

private theorem chart_directional_sub {f g : X → ℝ} {x : X} (c : Chart n X)
    (hx : x ∈ c.val.source)
    (hf : ContDiffAt ℝ 2 (f ∘ c.val.symm) (c.val x))
    (hg : ContDiffAt ℝ 2 (g ∘ c.val.symm) (c.val x)) (A : M) (z : V) :
    let B := A + chartLevi f c (c.val x)
    let C := A + chartLevi g c (c.val x)
    ∃ p q : ℝ → X, ∃ D : ℝ → ℝ, p 0 = x ∧ q 0 = x ∧
      (∀ᶠ r in 𝓝 0, HasDerivAt (fun s ↦ (f (p s) - g (p s)) + (f (q s) - g (q s))) (D r) r) ∧
      HasDerivAt D (4 * ((star z ⬝ᵥ (B *ᵥ z)).re - (star z ⬝ᵥ (C *ᵥ z)).re)) 0 := by
  intro B C
  let p := fun u : V ↦ fun s : ℝ ↦ c.val.symm (c.val x + s • u)
  have hp (u : V) : p u 0 = x := by simpa only [p,zero_smul,add_zero] using c.val.left_inv hx
  obtain ⟨D, hd, hd'⟩ := line_second_deriv (hf.sub hg) z
  obtain ⟨E, he, he'⟩ := line_second_deriv (hf.sub hg) (Complex.I • z)
  refine ⟨p z,p (Complex.I • z),D + E,hp _,hp _,?_,?_⟩
  · filter_upwards [hd, he] with r hr hr'
    exact hr.fun_add hr'
  · have hBC : B - C =
        leviMatrix (fderiv ℝ (fderiv ℝ ((f ∘ c.val.symm) - (g ∘ c.val.symm))) (c.val x)) := by
      rw [leviMatrix_fderiv_sub hf hg]
      exact add_sub_add_left_eq_sub _ _ _
    rw [← Complex.sub_re,← dotProduct_sub,← Matrix.sub_mulVec,hBC,dotProduct_leviMatrix]
    simp only [leviValue, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
    exact hd'.add he'

variable [CompactSpace X]

private theorem common_background_eq {f g : X × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hz : ∀ y, f (y,0) = g (y,0))
    (he : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y : X, ∃ (c : Chart n X) (A : M),
      let w := fun x ↦ f (x,t)
      let a := fun x ↦ g (x,t)
      let B := A + chartLevi w c (c.val y)
      let C := A + chartLevi a c (c.val y)
      y ∈ c.val.source ∧ ContDiffAt ℝ 2 (w ∘ c.val.symm) (c.val y) ∧
        ContDiffAt ℝ 2 (a ∘ c.val.symm) (c.val y) ∧ B.PosDef ∧ C.PosDef ∧
        HasDerivWithinAt (fun r ↦ f (y,r) - g (y,r)) (Real.log (B.det.re / C.det.re)) (Iio t) t)
    (x : X) {t : ℝ} (ht : t ∈ Ico 0 1) : f (x,t) = g (x,t) := by
  let : Nonempty (Chart n X) := ⟨⟨chartAt V x, chart_mem_atlas _ _⟩⟩
  choose! c A h using he
  let B := fun (u : X × ℝ → ℝ) (p : X × ℝ) ↦
    A p.2 p.1 + chartLevi (fun y ↦ u (y,p.2)) (c p.2 p.1) ((c p.2 p.1).val p.1)
  apply sub_eq_zero.mp
  refine parabolic_log_det_zero (A := B f) (B := B g)
    (hf.sub hg).continuousOn (fun y ↦ sub_eq_zero.mpr (hz y))
    (fun r hr y ↦ (h r hr y).2.2.2.1)
    (fun r hr y ↦ (h r hr y).2.2.2.2.1)
    (fun r hr y ↦ (h r hr y).2.2.2.2.2) ?_ x ht
  intro r hr y z
  have H := h r hr y
  exact chart_directional_sub (c r y) H.1 H.2.1 H.2.2.1 (A r y) z

variable {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {α : ℝ}
local notation "G" => (potentialDomain s e K U α)

/-- A graph variation whose reparametrization has the same residual as
the original variation agrees with its pullback. A common admissible
background and one common measuring chart at each spacetime point suffice. -/
theorem potentialValue_eq_of_pullback (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (u v : ↥G) (φ : X ≃ₜ X)
    (he : ∀ t, ∀ ht : t ∈ Ioo (0 : ℝ) 1, ∀ y : X, ∃ (i : ↥s) (A : M),
      let z := (e i).val y
      let w := fun x ↦ potentialValue v (φ.symm x,t)
      let B := A + chartLevi w (e i) z
      let C := A + chartLevi (fun x ↦ potentialValue u (x,t)) (e i) z
      y ∈ (e i).val.source ∧ z ∈ K i ∧ ContDiffAt ℝ 2 (w ∘ (e i).val.symm) z ∧
        A.PosDef ∧ B.PosDef ∧ C.PosDef ∧
        v.val.2.1.val.1 (φ.symm y,⟨t,Ioo_subset_Icc_self ht⟩) -
          Real.log (B.det.re / A.det.re) =
        u.val.2.1.val.1 (y,⟨t,Ioo_subset_Icc_self ht⟩) -
          Real.log (C.det.re / A.det.re))
    (x : X) {t : ℝ} (ht : t ∈ Ico 0 1) :
    potentialValue v (x,t) = potentialValue u (φ x,t) := by
  let f := fun p : X × ℝ ↦ potentialValue v (φ.symm p.1,p.2)
  have hf : Continuous f := v.val.1.continuous.comp
    ((φ.symm.continuous.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd))
  have hg : Continuous (potentialValue u) := u.val.1.continuous.comp
    (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
  have hz (y) : f (y,0) = potentialValue u (y,0) :=
    (v.property.1 (φ.symm y)).1.trans (u.property.1 y).1.symm
  suffices h : f (φ x,t) = potentialValue u (φ x,t) by
    simpa only [f,φ.symm_apply_apply] using h
  refine common_background_eq (n := n) hf hg hz ?_ (φ x) ht
  intro r hr y
  refine (he r hr y).elim fun i hh ↦ hh.elim fun A h ↦ ?_
  let τ : ↥J := ⟨r,Ioo_subset_Icc_self hr⟩
  have hc := (spatial_spec ho u i τ ((e i).val y) (hk i h.2.1)).1
  have ha := h.2.2.2
  refine ⟨e i,A,h.1,h.2.2.1,hc,ha.2.1,ha.2.2.1,?_⟩
  have hd := (potentialTime_spec v (φ.symm y) τ hr.1).sub (potentialTime_spec u y τ hr.1)
  have heq := log_residual_sub ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
  exact (congrArg (fun d ↦ HasDerivWithinAt (fun s ↦ f (y,s) - potentialValue u (y,s)) d
    (Iio r) r) heq).mp hd

end KAWA
