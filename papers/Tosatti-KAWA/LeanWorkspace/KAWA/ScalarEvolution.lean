module

public import LeanWorkspace.KAWA.FlowEvolution
public import LeanWorkspace.KAWA.ParabolicComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-! # Scalar evolution and the lower bound (3.21) along the geometric flow

The mixed derivatives are commuted on the open time interval. The argument
at the initial time uses joint continuity from smooth local extensions.
-/

public section

namespace KAWA

open Set Filter
open scoped ContDiff Manifold Matrix.Norms.Elementwise ComplexOrder Topology

section Mixed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {t : ℝ} {z : E} {f : ℝ → E → F} {g : E → F}

/-- A time derivative through one spatial derivative, locally for C² families. -/
theorem hasDerivAt_fderiv_space
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t,z))
    (hg : ∀ᶠ y in 𝓝 z, HasDerivAt (fun s ↦ f s y) (g y) t) :
    HasDerivAt (fun s ↦ fderiv ℝ (f s) z) (fderiv ℝ g z) t := by
  let D := fderiv ℝ (Function.uncurry f)
  let R := ContinuousLinearMap.inr ℝ ℝ E
  let u := ((1 : ℝ), (0 : E))
  let L := (ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip R
  let P := ContinuousLinearMap.apply ℝ F u
  have hd : DifferentiableAt ℝ D (t,z) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have he := hf.eventually (by simp)
  have ht : Tendsto (fun s ↦ (s,z)) (𝓝 t) (𝓝 (t,z)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hz : Tendsto (fun y ↦ (t,y)) (𝓝 z) (𝓝 (t,z)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hes : (fun s ↦ fderiv ℝ (f s) z) =ᶠ[𝓝 t] (L ∘ D ∘ fun s ↦ (s,z)) := by
    filter_upwards [ht.eventually he] with s hs
    exact ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right s z)).fderiv
  have heg : g =ᶠ[𝓝 z] (P ∘ D ∘ fun y ↦ (t,y)) := by
    filter_upwards [hg, hz.eventually he] with y hy hy'
    have h₀ : DifferentiableAt ℝ (Function.uncurry f) (t,y) := hy'.differentiableAt (by norm_num)
    have h := (h₀.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t y)).hasDerivAt
    exact hy.unique h
  have h₁ := (L.hasFDerivAt.comp t (hd.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t z))).hasDerivAt
  have h₂ := (P.hasFDerivAt.comp z (hd.hasFDerivAt.comp z (hasFDerivAt_prodMk_right t z))).fderiv
  rw [heg.fderiv_eq, h₂]
  convert h₁.congr_of_eventuallyEq hes using 1
  ext v
  exact hf.isSymmSndFDerivAt (by simp) (R v) u

/-- Joint smoothness at interior times in the local-extension convention. -/
theorem LocallySmoothOnProduct.interior {s : Set ℝ} {U : Set E}
    (hf : LocallySmoothOnProduct s U f) (ht : s ∈ 𝓝 t) (hz : U ∈ 𝓝 z) :
    ContDiffAt ℝ ∞ (Function.uncurry f) (t,z) := by
  obtain ⟨G, hG, he⟩ := hf t z (mem_of_mem_nhds ht) (mem_of_mem_nhds hz)
  rw [nhdsWithin_eq_nhds.mpr (prod_mem_nhds ht hz)] at he
  exact hG.congr_of_eventuallyEq he

/-- The time derivative of the spatial Hessian at every interior time. -/
theorem LocallySmoothOnProduct.hasDerivAt_hessian {s : Set ℝ} {U : Set E}
    (hf : LocallySmoothOnProduct s U f) (ht : s ∈ 𝓝 t) (hU : IsOpen U)
    (hg : ∀ y ∈ U, HasDerivAt (fun r ↦ f r y) (g y) t) (hz : z ∈ U) :
    HasDerivAt (fun r ↦ fderiv ℝ (fderiv ℝ (f r)) z) (fderiv ℝ (fderiv ℝ g) z) t := by
  apply hasDerivAt_fderiv_space (f := fun r ↦ fderiv ℝ (f r)) (g := fderiv ℝ g)
    (((hf.fderiv_space hU).interior ht (hU.mem_nhds hz)).of_le (by simp))
  filter_upwards [hU.eventually_mem hz] with y hy
  exact hasDerivAt_fderiv_space ((hf.interior ht (hU.mem_nhds hy)).of_le (by simp))
    ((hU.eventually_mem hy).mono hg)

private theorem compose_deriv {u : ℝ → E} {v : E} (L : E →L[ℝ] F)
    (h : HasDerivAt u (-v) t) : HasDerivAt (fun s ↦ -L (u s)) (L v) t := by
  have he := (L.hasFDerivAt.comp_hasDerivAt t h).neg
  rw [map_neg, neg_neg] at he
  exact he

end Mixed

local notation "V(" m ")" => (Fin m → ℂ)
local notation "M(" m ")" => Matrix (Fin m) (Fin m) ℂ
local notation "B(" m ")" => V(m) →L[ℝ] V(m) →L[ℝ] ℝ

variable {n : ℕ} {t T : ℝ}

/-- The complex Hessian is a real linear function of the real Hessian. -/
private noncomputable def leviCLM (n : ℕ) : (B(n)) →L[ℝ] M(n) :=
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

section Matrices

open Matrix
open scoped MatrixOrder

private theorem inverse_smooth {A : M(n)} (hi : IsUnit A.det) :
    ContDiffAt ℝ ∞ (fun m : M(n) ↦ m⁻¹) A := by
  have he : ContDiffAt ℝ ∞ (fun m : M(n) ↦ (m : Fin n → Fin n → ℂ)) A := contDiffAt_id
  have hd : ContDiffAt ℝ ∞ (fun m : M(n) ↦ m.det) A := by
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦
      contDiffAt_pi.mp (contDiffAt_pi.mp he (σ i)) i)
  have hinv := hd.inv hi.ne_zero
  refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    adjugate_apply]
  refine hinv.mul ?_
  simp only [det_apply']
  refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun k _ ↦ ?_)
  by_cases h : σ k = j
  · simp only [updateRow_apply, h, ite_true]
    exact contDiffAt_const
  simp only [updateRow_apply, ite_eq_right h]
  exact contDiffAt_pi.mp (contDiffAt_pi.mp he (σ k)) k

private theorem matrix_product_deriv {F G : ℝ → M(n)} {A B : M(n)}
    (hf : HasDerivAt F A t) (hg : HasDerivAt G B t) :
    HasDerivAt (fun r ↦ F r * G r) (A * G t + F t * B) t := by
  have h := (differentiableAt_matrix_mul hf.differentiableAt hg.differentiableAt).hasFDerivAt.hasDerivAt
  have hd := fderiv_matrix_mul_apply hf.differentiableAt hg.differentiableAt (1 : ℝ)
  have hA : fderiv ℝ F t 1 = A := hf.deriv
  have hB : fderiv ℝ G t 1 = B := hg.deriv
  rw [hd, hA, hB] at h
  exact h

private theorem matrix_inverse_deriv {F : ℝ → M(n)} {A : M(n)}
    (hf : HasDerivAt F A t) (hi : ∀ᶠ r in 𝓝 t, IsUnit (F r).det) :
    HasDerivAt (fun r ↦ (F r)⁻¹) (-((F t)⁻¹ * A * (F t)⁻¹)) t := by
  have hi' := hi.self_of_nhds
  have h : DifferentiableAt ℝ (fun r ↦ (F r)⁻¹) t :=
    ((inverse_smooth hi').differentiableAt (by simp)).comp t hf.differentiableAt
  have hp := matrix_product_deriv hf h.hasDerivAt
  have he : (fun r ↦ F r * (F r)⁻¹) =ᶠ[𝓝 t] (fun _ ↦ (1 : M(n))) :=
    hi.mono fun r hr ↦ mul_nonsing_inv (F r) hr
  have hu := hp.unique ((hasDerivAt_const t (1 : M(n))).congr_of_eventuallyEq he)
  have hzero := congrArg ((F t)⁻¹ * ·) hu
  rw [Matrix.mul_zero, Matrix.mul_add, nonsing_inv_mul_cancel_left _ _ hi',
    ← Matrix.mul_assoc] at hzero
  rw [← eq_neg_of_add_eq_zero_right hzero]
  exact h.hasDerivAt

private theorem matrix_trace_deriv {F : ℝ → M(n)} {A : M(n)} (hf : HasDerivAt F A t) :
    HasDerivAt (fun r ↦ (F r).trace.re) A.trace.re t := by
  let L := (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap
  exact (Complex.reCLM.comp L).hasFDerivAt.comp_hasDerivAt t hf

private theorem trace_square_nonneg {A B : M(n)} (ha : A.PosDef) (hb : B.IsHermitian) :
    0 ≤ (A⁻¹ * B * A⁻¹ * B).trace.re := by
  have h := ha.inv.posSemidef.mul_mul_conjTranspose_same B
  rw [hb.eq] at h
  obtain ⟨R, _, he⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp
    ha.inv.isStrictlyPositive
  have hp := (h.conjTranspose_mul_mul_same R).trace_nonneg
  rw [trace_mul_cycle, ← star_eq_conjTranspose, ← he] at hp
  simp only [Matrix.mul_assoc] at hp ⊢
  exact (Complex.nonneg_iff.mp hp).1

end Matrices

section Flow

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}

private theorem log_det_smooth (hw : IsKahlerRicciFlow w₀ w T) (e : Chart n X) :
    LocallySmoothOnProduct (Ico 0 T) e.val.target
      (fun s y ↦ Real.log (metricMatrix (w s) e y).det.re) := by
  intro s y hs hy
  obtain ⟨G, hG, he⟩ := hw.1 e s y hs hy
  have hd : ContDiffAt ℝ ∞ (fun p ↦ (G p).det) (s,y) := by
    change ContDiffAt ℝ ∞ (fun p ↦ (G p : Fin n → Fin n → ℂ)) (s,y) at hG
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦
      contDiffAt_pi.mp (contDiffAt_pi.mp hG (σ i)) i)
  have heq : metricMatrix (w s) e y = G (s,y) := he.eq_of_nhdsWithin ⟨hs, hy⟩
  have hp := metricMatrix_det_pos (hw.2.2.choose s hs) e hy
  rw [heq] at hp
  exact ⟨_, (Complex.reCLM.contDiff.contDiffAt.comp (s,y) hd).log hp.ne',
    he.fun_comp (fun A ↦ Real.log A.det.re)⟩

/-- The chart expression of the Ricci tensor evolves by the complex
Hessian of the scalar curvature. -/
theorem IsKahlerRicciFlow.hasDerivAt_ricciMatrix (hw : IsKahlerRicciFlow w₀ w T)
    (ht : t ∈ Ioo 0 T) (hp : IsKahler (w t)) (e : Chart n X) {z : V(n)}
    (hz : z ∈ e.val.target) :
    HasDerivAt (fun s ↦ -leviMatrix (fderiv ℝ
      (fderiv ℝ (fun y ↦ Real.log (metricMatrix (w s) e y).det.re)) z))
      (metricMatrix (ddC n X (scalarCurvature (w t) hp)) e z) t := by
  let g := scalarCurvature (w t) hp ∘ e.val.symm
  have ht' := Ico_mem_nhds ht.1 ht.2
  have hg (y : V(n)) (hy : y ∈ e.val.target) :
      HasDerivAt (fun s ↦ Real.log (metricMatrix (w s) e y).det.re) ((-g) y) t := by
    have h := ((hw.hasDerivWithinAt_det_re ⟨ht.1.le, ht.2⟩ hp e hy).log
      (metricMatrix_det_pos hp e hy).ne').hasDerivAt ht'
    rw [mul_div_cancel_left₀ _ (metricMatrix_det_pos hp e hy).ne'] at h
    exact h
  have hh := (log_det_smooth hw e).hasDerivAt_hessian (g := -g) ht' e.val.open_target hg hz
  have he : fderiv ℝ (fderiv ℝ (-g)) z = -fderiv ℝ (fderiv ℝ g) z := by
    simp only [show fderiv ℝ (-g) = -fderiv ℝ g from funext fun _ ↦ fderiv_neg, fderiv_neg]
  rw [he] at hh
  rw [metricMatrix_ddC _ e hz]
  exact compose_deriv (E := B(n)) (F := M(n))
    (u := fun s ↦ fderiv ℝ (fderiv ℝ (fun y ↦ Real.log (metricMatrix (w s) e y).det.re)) z)
    (v := fderiv ℝ (fderiv ℝ g) z) (leviCLM n) hh

private noncomputable def chartScalar (b : ↥(closedForms n X)) (e : Chart n X)
    (z : V(n)) : ℝ :=
  ((metricMatrix b e z)⁻¹ * (-leviMatrix
    (fderiv ℝ (fderiv ℝ (fun y ↦ Real.log (metricMatrix b e y).det.re)) z))).trace.re

private theorem chartScalar_eq (hb : IsKahler b) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) :
    chartScalar b e z = scalarCurvature b hb (e.val.symm z) := by
  rw [chartScalar, ← ricciForm_matrix_levi hb e hz, ← metricTrace_apply hb _ e hz,
    Complex.ofReal_re]
  rfl

private theorem chartScalar_derivative (hw : IsKahlerRicciFlow w₀ w T)
    (ht : t ∈ Ioo 0 T) (hp : IsKahler (w t)) (e : Chart n X) {z : V(n)}
    (hz : z ∈ e.val.target) :
    let A := metricMatrix (w t) e z
    let B := metricMatrix (ricciForm (w t) hp) e z
    HasDerivAt (fun s ↦ chartScalar (w s) e z)
      ((A⁻¹ * B * A⁻¹ * B).trace.re +
        complexLaplacian hp (scalarCurvature (w t) hp) (e.val.symm z)) t := by
  have h1 := (hw.hasDerivWithinAt_metricMatrix ⟨ht.1.le, ht.2⟩ hp e hz).hasDerivAt
    (Ico_mem_nhds ht.1 ht.2)
  have hi : ∀ᶠ s in 𝓝 t, IsUnit (metricMatrix (w s) e z).det := by
    filter_upwards [Ico_mem_nhds ht.1 ht.2] with s hs
    exact isUnit_iff_ne_zero.mpr (metricMatrix_posDef (hw.2.2.choose s hs) e hz).det_pos.ne'
  have h2 := matrix_inverse_deriv h1 hi
  rw [Matrix.mul_neg, Matrix.neg_mul, neg_neg] at h2
  have h3 := hw.hasDerivAt_ricciMatrix ht hp e hz
  have h := matrix_trace_deriv (matrix_product_deriv h2 h3)
  rw [← ricciForm_matrix_levi hp e hz, Matrix.trace_add, Complex.add_re, ← metricTrace_apply hp _ e hz,
    Complex.ofReal_re] at h
  exact h

private theorem cont_prod_matrix :
    Continuous (fun p : M(n) × B(n) ↦ (p.1 * (-leviMatrix p.2)).trace.re) := by
  have hl : Continuous (fun a : B(n) ↦ leviMatrix a) := (leviCLM n).continuous
  have he : Continuous (fun p : M(n) × B(n) ↦ p.1 * (-leviMatrix p.2)) :=
    continuous_fst.matrix_mul ((hl.comp continuous_snd).neg)
  exact Complex.reCLM.continuous.comp he.matrix_trace

private theorem cont_inverse {E : Type*} [TopologicalSpace E] {s : Set E}
    {p : E} {A : E → M(n)} (ha : ContinuousWithinAt A s p) (hi : IsUnit (A p).det) :
    ContinuousWithinAt (fun x ↦ (A x)⁻¹) s p :=
  (inverse_smooth hi).continuousAt.comp_continuousWithinAt ha

private theorem chartScalar_continuous (hw : IsKahlerRicciFlow w₀ w T) (e : Chart n X) :
    ContinuousOn (fun p : ℝ × V(n) ↦ chartScalar (w p.1) e p.2)
      (Ico 0 T ×ˢ e.val.target) := by
  have hL := (((log_det_smooth hw e).fderiv_space e.val.open_target).fderiv_space
    e.val.open_target).continuousOn
  intro p hp
  have hA := (hw.1 e).continuousOn p hp
  have hi := cont_inverse hA
    (isUnit_iff_ne_zero.mpr (metricMatrix_posDef (hw.2.2.choose p.1 hp.1) e hp.2).det_pos.ne')
  have hh := hi.prodMk (hL p hp)
  have he := (cont_prod_matrix (n := n)).continuousAt.comp_continuousWithinAt hh
  exact he

omit [IsManifold 𝓘(ℂ, V(n)) ω X] [CompactSpace X] [T2Space X] in
private theorem glue_continuity {R : X × ℝ → ℝ}
    (hf : ∀ e : Chart n X, ContinuousOn (fun q : ℝ × V(n) ↦ R (e.val.symm q.2, q.1))
      (Ico 0 T ×ˢ e.val.target)) :
    ContinuousOn R (univ ×ˢ Ico 0 T) := by
  rintro ⟨x,s⟩ hp
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ x⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  let j := fun p : X × ℝ ↦ (p.2, e.val p.1)
  have hj : ContinuousAt j (x,s) :=
    continuous_snd.continuousAt.prodMk ((e.val.continuousAt hx).comp continuous_fst.continuousAt)
  have hu : ∀ᶠ p in 𝓝[univ ×ˢ Ico 0 T] (x,s), p.1 ∈ e.val.source :=
    (continuous_fst.continuousAt.continuousWithinAt).eventually
      (e.val.open_source.eventually_mem hx)
  have hj' : Tendsto j (𝓝[univ ×ˢ Ico 0 T] (x,s)) (𝓝[Ico 0 T ×ˢ e.val.target] (j (x,s))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hj.continuousWithinAt, ?_⟩
    filter_upwards [hu, self_mem_nhdsWithin] with p hp' hp''
    exact ⟨hp''.2, e.val.map_source hp'⟩
  have hc := hf e (j (x,s)) ⟨hp.2, e.val.map_source hx⟩
  have hc' : ContinuousWithinAt (fun p : X × ℝ ↦ R (e.val.symm (e.val p.1), p.2))
      (univ ×ˢ Ico 0 T) (x,s) := hc.tendsto.comp hj'
  apply hc'.congr_of_eventuallyEq_of_mem _ hp
  exact hu.mono fun p hp' ↦ by simp only [e.val.left_inv hp']

private theorem scalar_continuous (hw : IsKahlerRicciFlow w₀ w T)
    {R : X × ℝ → ℝ} (hR : ∀ s (hs : s ∈ Ico 0 T) (x : X),
      R (x,s) = scalarCurvature (w s) (hw.2.2.choose s hs) x) :
    ContinuousOn R (univ ×ˢ Ico 0 T) := by
  apply glue_continuity (n := n)
  intro e
  apply (chartScalar_continuous hw e).congr
  intro p hp
  exact (hR p.1 hp.1 _).trans (chartScalar_eq (hw.2.2.choose p.1 hp.1) e hp.2).symm

/-- The scalar curvature of every solution of (1.1) is jointly continuous
up to time zero. On the interior its heat operator is the squared Ricci norm,
written as the coordinate contraction tr(g⁻¹ Ric g⁻¹ Ric) in every chart.
The first equality prescribes the function on the entire time domain. -/
theorem IsKahlerRicciFlow.scalar_heat (hw : IsKahlerRicciFlow w₀ w T) :
    ∃ R : X × ℝ → ℝ, ContinuousOn R (univ ×ˢ Ico 0 T) ∧
      (∀ s (hs : s ∈ Ico 0 T) (x : X), R (x,s) = scalarCurvature (w s) (hw.2.2.choose s hs) x) ∧
      ∀ s (hs : s ∈ Ioo 0 T) (e : Chart n X) z, z ∈ e.val.target →
        let hp := hw.2.2.choose s ⟨hs.1.le, hs.2⟩
        let A := metricMatrix (w s) e z
        let B := metricMatrix (ricciForm (w s) hp) e z
        0 ≤ (A⁻¹ * B * A⁻¹ * B).trace.re ∧
        HasDerivAt (fun r ↦ R (e.val.symm z,r)) ((A⁻¹ * B * A⁻¹ * B).trace.re +
          complexLaplacian hp (scalarCurvature (w s) hp) (e.val.symm z)) s := by
  let R : X × ℝ → ℝ := fun p ↦
    let e : Chart n X := ⟨chartAt V(n) p.1, chart_mem_atlas _ p.1⟩
    chartScalar (w p.2) e (e.val p.1)
  have hR (s : ℝ) (hs : s ∈ Ico 0 T) (x : X) :
      R (x,s) = scalarCurvature (w s) (hw.2.2.choose s hs) x := by
    let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ x⟩
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have h := chartScalar_eq (hw.2.2.choose s hs) e (e.val.map_source hx)
    rw [e.val.left_inv hx] at h
    exact h
  refine ⟨R, scalar_continuous hw hR, hR, ?_⟩
  intro s hs e z hz hp A B
  refine ⟨trace_square_nonneg (metricMatrix_posDef hp e hz)
    (metricMatrix_isHermitian _ e hz), ?_⟩
  apply (chartScalar_derivative hw hs hp e hz).congr_of_eventuallyEq
  filter_upwards [Ico_mem_nhds hs.1 hs.2] with r hr
  exact (hR r hr _).trans (chartScalar_eq (hw.2.2.choose r hr) e hz).symm

/-- Every lower bound of the initial scalar curvature persists on the
entire solution interval. This includes the right endpoint of each compact
subinterval used in the maximum principle. -/
theorem IsKahlerRicciFlow.scalar_lower (hw : IsKahlerRicciFlow w₀ w T)
    (h₀ : IsKahler w₀) {m : ℝ} (hm : ∀ x, m ≤ scalarCurvature w₀ h₀ x)
    (ht : t ∈ Ico 0 T) (hp : IsKahler (w t)) (x : X) : m ≤ scalarCurvature (w t) hp x := by
  obtain ⟨R, hc, hR, hheat⟩ := hw.scalar_heat
  have hsub : Icc 0 t ⊆ Ico 0 T := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hi (y : X) : -(R (y,0)) ≤ -m := by
    apply neg_le_neg
    rw [hR 0 ⟨le_rfl, ht.1.trans_lt ht.2⟩]
    have he := hw.2.1
    subst w₀
    exact hm y
  rw [← hR t ht x]
  apply neg_le_neg_iff.mp
  refine parabolic_maximum (f := fun p ↦ -R p) ((hc.mono (prod_mono_right hsub)).neg)
    hi ?_ x (show t ∈ Icc 0 t from ⟨ht.1, le_rfl⟩)
  intro s hs y hmax
  have hs' : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hp' := hw.2.2.choose s ⟨hs.1.le, hs'.2⟩
  have hmin : IsLocalMin (⇑(scalarCurvature (w s) hp')) y := by
    refine Eventually.of_forall fun q ↦ ?_
    rw [← hR s ⟨hs.1.le, hs'.2⟩ y, ← hR s ⟨hs.1.le, hs'.2⟩ q]
    exact neg_le_neg_iff.mp (hmax q)
  let e : Chart n X := ⟨chartAt V(n) y, chart_mem_atlas _ y⟩
  have hy : y ∈ e.val.source := mem_chart_source _ _
  obtain ⟨hn, hd⟩ := hheat s hs' e _ (e.val.map_source hy)
  rw [e.val.left_inv hy] at hd
  exact ⟨_, hd.neg.hasDerivWithinAt,
    neg_nonpos.mpr (add_nonneg hn (complexLaplacian_minimum hp' _ hmin))⟩

/-- The first inequality in (3.21) without a nonemptiness assumption. -/
theorem IsKahlerRicciFlow.scalar_inf_le (hw : IsKahlerRicciFlow w₀ w T)
    (h₀ : IsKahler w₀) (ht : t ∈ Ico 0 T) (hp : IsKahler (w t)) :
    (⨅ x : X, scalarCurvature w₀ h₀ x) ≤ ⨅ x : X, scalarCurvature (w t) hp x := by
  by_cases hX : Nonempty X
  · have h := isCompact_range (scalarCurvature w₀ h₀).contMDiff.continuous
    exact le_ciInf (hw.scalar_lower h₀ (ciInf_le h.bddBelow) ht hp)
  · have h : IsEmpty X := not_nonempty_iff.mp hX
    simp

/-- Both bounds in (3.21), with the positive constant chosen before any
solution or solution time. -/
theorem initial_scalar_bound (h₀ : IsKahler w₀) :
    ∃ C : ℝ, 0 < C ∧ -C ≤ (⨅ x : X, scalarCurvature w₀ h₀ x) ∧
      ∀ (T : ℝ) (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T)
        t (ht : t ∈ Ico 0 T), (⨅ x : X, scalarCurvature w₀ h₀ x) ≤
        ⨅ x : X, scalarCurvature (w t) (hw.2.2.choose t ht) x := by
  let m := ⨅ x : X, scalarCurvature w₀ h₀ x
  refine ⟨max (-m) 1, zero_lt_one.trans_le (le_max_right _ _), ?_, ?_⟩
  · exact neg_le.mpr (le_max_left _ _)
  · exact fun _ _ hw _ ht ↦ hw.scalar_inf_le h₀ ht _

end Flow

end KAWA
