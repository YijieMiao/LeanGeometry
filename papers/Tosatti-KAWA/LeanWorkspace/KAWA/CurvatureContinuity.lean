module
public import LeanWorkspace.KAWA.CurvatureChange
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Joint continuity of the full curvature norm along an actual solution -/

public section
namespace KAWA
open Matrix Filter Set
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise Kronecker ComplexOrder ENNReal
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => (Fin n → ℂ)

private theorem inverse_smooth {A : M} (hi : IsUnit A.det) :
    ContDiffAt ℝ ∞ (fun m : M ↦ m⁻¹) A := by
  have he : ContDiffAt ℝ ∞ (fun m : M ↦ (m : Fin n → Fin n → ℂ)) A := contDiffAt_id
  have hd : ContDiffAt ℝ ∞ (fun m : M ↦ m.det) A := by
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


omit [IsManifold 𝓘(ℂ, V) ω X] [CompactSpace X] [T2Space X] in
private theorem glue_continuity {R : X × ℝ → ℝ}
    (hf : ∀ e : Chart n X, ContinuousOn (fun q : ℝ × V ↦ R (e.val.symm q.2, q.1))
      (Ico 0 T ×ˢ e.val.target)) :
    ContinuousOn R (univ ×ˢ Ico 0 T) := by
  rintro ⟨x,s⟩ hp
  let e : Chart n X := ⟨chartAt V x, chart_mem_atlas _ x⟩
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


private theorem matrix_product_smooth {g h : ℝ × V → M} {p : ℝ × V}
    (hg : ContDiffAt ℝ ∞ g p) (hh : ContDiffAt ℝ ∞ h p) :
    ContDiffAt ℝ ∞ (fun q ↦ g q * h q) p := by
  change ContDiffAt ℝ ∞ (fun q ↦ (g q : Fin n → Fin n → ℂ)) p at hg
  change ContDiffAt ℝ ∞ (fun q ↦ (h q : Fin n → Fin n → ℂ)) p at hh
  refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ ↦ (contDiffAt_pi.mp (contDiffAt_pi.mp hg i) k).mul
    (contDiffAt_pi.mp (contDiffAt_pi.mp hh k) j)

private theorem local_symbol (hw : IsKahlerRicciFlow w₀ w T) (e : Chart n X) (k : Fin n) :
    LocallySmoothOnProduct (Ico 0 T) e.val.target (fun s y ↦ chernSymbol (w s) e y k) := by
  intro t z ht hz
  obtain ⟨G,hG,he⟩ := hw.1 e t z ht hz
  obtain ⟨D,hD,hd⟩ := ((hw.1 e).fderiv_space e.val.open_target) t z ht hz
  have hi : IsUnit (G (t,z)).det := by
    rw [← he.eq_of_nhdsWithin ⟨ht,hz⟩]
    exact isUnit_iff_ne_zero.mpr (metricMatrix_posDef (hw.2.2.choose t ht) e hz).det_pos.ne'
  let v : V := Pi.single k 1
  refine ⟨_, matrix_product_smooth ((inverse_smooth hi).comp (t,z) hG)
    (((hD.clm_apply (contDiffAt_const (c := v))).sub
      ((hD.clm_apply (contDiffAt_const (c := Complex.I • v))).const_smul Complex.I)).const_smul
        (2 : ℂ)⁻¹), ?_⟩
  filter_upwards [he,hd] with p hp hp'
  unfold chernSymbol wirtinger
  erw [hp,hp']
  rfl

private theorem local_lowered (hw : IsKahlerRicciFlow w₀ w T) (e : Chart n X) (k l : Fin n) :
    LocallySmoothOnProduct (Ico 0 T) e.val.target (fun s y ↦ loweredCurvature (w s) e y k l) := by
  intro t z ht hz
  obtain ⟨G,hG,he⟩ := hw.1 e t z ht hz
  obtain ⟨D,hD,hd⟩ := ((local_symbol hw e k).fderiv_space e.val.open_target) t z ht hz
  let v : V := Pi.single l 1
  refine ⟨_, matrix_product_smooth hG
    ((((hD.clm_apply (contDiffAt_const (c := v))).add
      ((hD.clm_apply (contDiffAt_const (c := Complex.I • v))).const_smul Complex.I)).const_smul
        (2 : ℂ)⁻¹).neg), ?_⟩
  filter_upwards [he,hd] with p hp hp'
  unfold loweredCurvature chernCurvature wirtingerBar
  erw [hp,hp']

local notation "Q" => Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ

private theorem curv_contraction_cont :
    Continuous (fun p : M × Q ↦ Real.sqrt
      (((p.1 ⊗ₖ p.1) * p.2 * (p.1 ⊗ₖ p.1) * p.2ᴴ).trace.re)) := by
  have h : Continuous (fun p : M × Q ↦ p.1 ⊗ₖ p.1) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact ((continuous_apply _).comp ((continuous_apply _).comp continuous_fst)).mul
      ((continuous_apply _).comp ((continuous_apply _).comp continuous_fst))
  exact Real.continuous_sqrt.comp (Complex.continuous_re.comp
    (((h.matrix_mul continuous_snd).matrix_mul h).matrix_mul
      continuous_snd.matrix_conjTranspose).matrix_trace)

private theorem inv_cont {E : Type*} [TopologicalSpace E] {s : Set E}
    {p : E} {A : E → M} (ha : ContinuousWithinAt A s p) (hi : IsUnit (A p).det) :
    ContinuousWithinAt (fun x ↦ (A x)⁻¹) s p :=
  (inverse_smooth hi).continuousAt.comp_continuousWithinAt ha

theorem continuousOn_riemannNorm (hw : IsKahlerRicciFlow w₀ w T) :
    ContinuousOn (fun p : X × ℝ ↦ riemannNorm (w p.2) p.1) (univ ×ˢ Ico 0 T) := by
  apply glue_continuity (n := n)
  intro e
  have hc : ContinuousOn (fun p : ℝ × V ↦ curvatureComponents (w p.1) e p.2)
      (Ico 0 T ×ˢ e.val.target) := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    have h := (local_lowered hw e j.2 i.2).continuousOn
    exact ((Matrix.entryLinearMap ℂ ℂ i.1 j.1).toContinuousLinearMap.continuous).comp_continuousOn h
  have h : ContinuousOn (fun p : ℝ × V ↦ curvatureNorm (w p.1) e p.2)
      (Ico 0 T ×ˢ e.val.target) := by
    intro p hp
    have hi := inv_cont ((hw.1 e).continuousOn p hp)
      (isUnit_iff_ne_zero.mpr (metricMatrix_posDef (hw.2.2.choose p.1 hp.1) e hp.2).det_pos.ne')
    have hh := hi.prodMk (hc p hp)
    have ht := (curv_contraction_cont (n := n)).continuousAt.comp_continuousWithinAt hh
    exact ht
  exact h.congr fun p hp ↦ riemannNorm_apply (hw.2.2.choose p.1 hp.1) e hp.2

end KAWA
