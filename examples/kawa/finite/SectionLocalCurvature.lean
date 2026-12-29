module

public import SectionLocalPotential
public import LeanGeometry.KahlerRicciFlow.CurvatureContinuity
import LeanGeometry.Geometry.Kahler.LoweredCurvature
import all LeanGeometry.KahlerRicciFlow.CurvatureContinuity
import all OpenSubset
import all LeanGeometry.Geometry.Kahler.ComponentPotential
import all EndMetricJets

/-!
# Curvature at a point of smooth convergence

For the reverse implication in KAWA Proposition 4.7 one needs a bound
on some neighborhood of a point. Obtain a joint space-time limit of the norm by
evaluating the first two real derivatives of the metric matrix and the
inverse at a moving point.
-/

public section
noncomputable section
namespace KAWA
open Complex Matrix Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder Topology ENNReal

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 420000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ


variable {w : ℝ → ↥(closedForms n X)} {T : ℝ}
open TopologicalSpace

local notation "Alt" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Q" => Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ
open OpenDomain (restrictForm)

variable {U : Opens X} [Nonempty U] {a : ↥(closedForms n U)}

omit [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, V) ω X] in
private theorem metric_jet_joint_limit (hs : SmoothTerminalOn U w T a)
    (e : Chart n U) {z : V} (hz : z ∈ e.val.target) (m : ℕ) :
    Tendsto (fun p : ℝ × V ↦ iteratedFDeriv ℝ m (metricMatrix (w p.1) (ambientChart e)) p.2)
      ((𝓝[<] T) ×ˢ 𝓝 z) (𝓝 (iteratedFDeriv ℝ m (metricMatrix a e) z)) := by
  obtain ⟨K,hK,hi,hKe⟩ := exists_compact_between isCompact_singleton e.val.open_target
    (singleton_subset_iff.mpr hz)
  let L := metricCoefficientMap e
  let A := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin m ↦ V) Alt Mat L
  have h := hs e m K hK hKe
  have hA : TendstoUniformlyOn (fun t ↦ A ∘ iteratedFDeriv ℝ m ((restrictForm U (w t)).val e))
      (A ∘ iteratedFDeriv ℝ m (a.val e)) (𝓝[<] T) K := by
    intro u hu
    exact h _ (A.uniformContinuous hu)
  have he : EqOn (A ∘ iteratedFDeriv ℝ m (a.val e)) (iteratedFDeriv ℝ m (metricMatrix a e)) K :=
    fun y hy ↦ (L.iteratedFDeriv_comp_left (a.property.2.1 e y (hKe hy)).1 (i := m) (by simp)).symm
  have hw (t : ℝ) : EqOn (A ∘ iteratedFDeriv ℝ m ((restrictForm U (w t)).val e))
      (iteratedFDeriv ℝ m (metricMatrix (w t) (ambientChart e))) K := by
    intro y hy
    change A (iteratedFDeriv ℝ m (restrictedData (w t).val e) y) = _
    rw [((restrictedData_eq (w t).val e (hKe hy)).iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
    exact (L.iteratedFDeriv_comp_left ((w t).property.2.1 _ y
      (ambientChart_target e (hKe hy))).1 (i := m) (by simp)).symm
  have hlim := (hA.congr_right he).congr (Eventually.of_forall hw)
  have hp : TendstoUniformlyOn (fun p : ℝ × V ↦
      iteratedFDeriv ℝ m (metricMatrix (w p.1) (ambientChart e)))
      (iteratedFDeriv ℝ m (metricMatrix a e)) ((𝓝[<] T) ×ˢ 𝓝 z) K := by
    intro u hu
    exact tendsto_fst.eventually (hlim u hu)
  have hy : Tendsto Prod.snd ((𝓝[<] T) ×ˢ 𝓝 z) (𝓝[K] z) := by
    rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp (hi (mem_singleton _)))]
    exact tendsto_snd
  exact hp.tendsto_comp ((metricMatrix_smooth a e hz).continuousAt_iteratedFDeriv
    (by simp)).continuousWithinAt hy

private theorem mat_mul_limit {l : Filter (ℝ × V)} {f g : ℝ × V → Mat} {F G : Mat}
    (hf : Tendsto f l (𝓝 F)) (hg : Tendsto g l (𝓝 G)) :
    Tendsto (fun p ↦ f p * g p) l (𝓝 (F * G)) := by
  have hm : Continuous (fun p : Mat × Mat ↦ p.1 * p.2) := continuous_fst.matrix_mul continuous_snd
  exact (hm.tendsto (F,G)).comp (hf.prodMk_nhds hg)

omit [CompactSpace X] in
private theorem inverse_joint_limit (ha : OpenDomain.IsKahler a) (hs : SmoothTerminalOn U w T a)
    (e : Chart n U) {z : V} (hz : z ∈ e.val.target) :
    Tendsto (fun p : ℝ × V ↦ (metricMatrix (w p.1) (ambientChart e) p.2)⁻¹)
      ((𝓝[<] T) ×ˢ 𝓝 z) (𝓝 (metricMatrix a e z)⁻¹) := by
  have hi := isUnit_iff_ne_zero.mpr (OpenDomain.metricMatrix_posDef ha e hz).det_pos.ne'
  have h : Tendsto (fun p : ℝ × V ↦ metricMatrix (w p.1) (ambientChart e) p.2)
      ((𝓝[<] T) ×ˢ 𝓝 z) (𝓝 (metricMatrix a e z)) :=
    ((continuousMultilinearCurryFin0 ℝ V Mat).continuous.tendsto _).comp
      (metric_jet_joint_limit hs e hz 0)
  exact (inverse_smooth hi).continuousAt.tendsto.comp h

omit [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, V) ω X] in
private theorem derivative_joint_limit (hs : SmoothTerminalOn U w T a)
    (e : Chart n U) {z : V} (hz : z ∈ e.val.target) (u : V) :
    Tendsto (fun p : ℝ × V ↦ fderiv ℝ (metricMatrix (w p.1) (ambientChart e)) p.2 u)
      ((𝓝[<] T) ×ˢ 𝓝 z) (𝓝 (fderiv ℝ (metricMatrix a e) z u)) := by
  have h := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ V) Mat ![u]).continuous.tendsto
    _).comp (metric_jet_joint_limit hs e hz 1)
  change Tendsto (fun p : ℝ × V ↦ iteratedFDeriv ℝ 1 (metricMatrix (w p.1) (ambientChart e))
      p.2 ![u]) _ (𝓝 (iteratedFDeriv ℝ 1 (metricMatrix a e) z ![u])) at h
  simp only [iteratedFDeriv_one_apply] at h
  exact h

omit [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, V) ω X] in
private theorem hessian_joint_limit (hs : SmoothTerminalOn U w T a)
    (e : Chart n U) {z : V} (hz : z ∈ e.val.target) (u v : V) :
    Tendsto (fun p : ℝ × V ↦ fderiv ℝ (fderiv ℝ (metricMatrix (w p.1) (ambientChart e))) p.2 u v)
      ((𝓝[<] T) ×ˢ 𝓝 z) (𝓝 (fderiv ℝ (fderiv ℝ (metricMatrix a e)) z u v)) := by
  have h := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ V) Mat ![u,v]).continuous.tendsto
    _).comp (metric_jet_joint_limit hs e hz 2)
  change Tendsto (fun p : ℝ × V ↦ iteratedFDeriv ℝ 2 (metricMatrix (w p.1) (ambientChart e))
      p.2 ![u,v]) _ (𝓝 (iteratedFDeriv ℝ 2 (metricMatrix a e) z ![u,v])) at h
  simp only [iteratedFDeriv_two_apply] at h
  exact h

omit [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, V) ω X] in
private theorem mixed_joint_limit (hs : SmoothTerminalOn U w T a)
    (e : Chart n U) {z : V} (hz : z ∈ e.val.target) (u v : V) :
    Tendsto (fun p : ℝ × V ↦ wirtingerBar
      (fun y ↦ wirtinger (metricMatrix (w p.1) (ambientChart e)) y v) p.2 u)
      ((𝓝[<] T) ×ˢ 𝓝 z) (𝓝 (wirtingerBar (fun y ↦ wirtinger (metricMatrix a e) y v) z u)) := by
  have h (d : V) : Tendsto (fun p : ℝ × V ↦ fderiv ℝ
      (fun y ↦ wirtinger (metricMatrix (w p.1) (ambientChart e)) y v) p.2 d)
      ((𝓝[<] T) ×ˢ 𝓝 z) (𝓝 (fderiv ℝ (fun y ↦ wirtinger (metricMatrix a e) y v) z d)) := by
    erw [fderiv_wirtinger_apply ((metricMatrix_smooth a e hz).of_le (by simp)) d v]
    refine (((hessian_joint_limit hs e hz d v).sub
      ((hessian_joint_limit hs e hz d (I • v)).const_smul I)).const_smul (2 : ℂ)⁻¹).congr' ?_
    filter_upwards [tendsto_snd.eventually (e.val.open_target.eventually_mem hz)] with p hp
    exact (fderiv_wirtinger_apply ((metricMatrix_smooth (w p.1) _ (ambientChart_target e hp)).of_le
      (by simp)) d v).symm
  exact ((h u).add ((h (I • u)).const_smul I)).const_smul (2 : ℂ)⁻¹

private theorem lowered_joint_limit (hw : IsKahlerRicciFlow b w T) (hT : 0 < T)
    (ha : OpenDomain.IsKahler a) (hs : SmoothTerminalOn U w T a)
    (e : Chart n U) {z : V} (hz : z ∈ e.val.target) (k l : Fin n) :
    ∃ R : Mat, Tendsto (fun p : ℝ × V ↦ loweredCurvature (w p.1) (ambientChart e) p.2 k l)
      ((𝓝[<] T) ×ˢ 𝓝 z) (𝓝 R) := by
  let u : V := Pi.single l 1
  let v : V := Pi.single k 1
  have h := derivative_joint_limit hs e hz
  have h₁ := ((h u).add ((h (I • u)).const_smul I)).const_smul (2 : ℂ)⁻¹
  have h₂ := ((h v).sub ((h (I • v)).const_smul I)).const_smul (2 : ℂ)⁻¹
  have h₃ := (mixed_joint_limit hs e hz u v).neg.add
    (mat_mul_limit h₁ (mat_mul_limit (inverse_joint_limit ha hs e hz) h₂))
  refine ⟨_,h₃.congr' ?_⟩
  have ht : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)]
      with t ht ht₀ using ⟨le_of_lt ht₀,ht⟩
  filter_upwards [tendsto_snd.eventually (e.val.open_target.eventually_mem hz),
    tendsto_fst.eventually ht] with p hp ht'
  exact (loweredCurvature_product (hw.2.2.choose _ ht') _ (ambientChart_target e hp) k l).symm

private theorem curvature_joint_limit (hw : IsKahlerRicciFlow b w T) (hT : 0 < T)
    (ha : OpenDomain.IsKahler a) (hs : SmoothTerminalOn U w T a)
    (e : Chart n U) {z : V} (hz : z ∈ e.val.target) :
    ∃ C : ℝ, Tendsto (fun p : ℝ × V ↦ curvatureNorm (w p.1) (ambientChart e) p.2)
      ((𝓝[<] T) ×ˢ 𝓝 z) (𝓝 C) := by
  choose R hR using lowered_joint_limit hw hT ha hs e hz
  let F : (Fin n → Fin n → Mat) → Q := fun q ↦ Matrix.of fun i j ↦ q j.2 i.2 i.1 j.1
  have hF : Continuous F := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact (Matrix.entryLinearMap ℂ ℂ i.1 j.1).toContinuousLinearMap.continuous.comp
      ((continuous_apply i.2).comp (continuous_apply j.2))
  let L := (𝓝[<] T) ×ˢ 𝓝 z
  have hR' : Tendsto (fun p : ℝ × V ↦ loweredCurvature (w p.1) (ambientChart e) p.2)
      L (𝓝 R) := tendsto_pi_nhds.mpr fun k ↦ tendsto_pi_nhds.mpr fun l ↦ hR k l
  have hc := (hF.tendsto R).comp hR'
  have h := ((curv_contraction_cont (n := n)).tendsto
    ((metricMatrix a e z)⁻¹, F R)).comp ((inverse_joint_limit ha hs e hz).prodMk_nhds hc)
  exact ⟨_,h⟩

/-- Smooth convergence on a neighborhood to a genuine Kähler form rules
out singularity at each of its points. A compact earlier time slab supplies
the bound needed before the neighborhood of the terminal time. -/
theorem notMem_singularitySet_of_smoothTerminalOn (hw : IsKahlerRicciFlow b w T) (hT : 0 < T)
    (ha : OpenDomain.IsKahler a) (hs : SmoothTerminalOn U w T a)
    {x : X} (hx : x ∈ U) : x ∉ singularitySet w T := by
  let y : U := ⟨x,hx⟩
  let e := achart V y
  let z := e.val y
  have hy : y ∈ e.val.source := mem_chart_source _ _
  have hz : z ∈ e.val.target := e.val.map_source hy
  let i := ambientChart e
  have hix : i.val.symm z = x := by
    rw [show i.val.symm z = (e.val.symm z).val from (ambientChart_inv e hz).symm]
    exact congrArg Subtype.val (e.val.left_inv hy)
  have hx' : x ∈ i.val.source := hix ▸ i.val.map_target (ambientChart_target e hz)
  have hiz : i.val x = z := (ambientChart_apply e y).symm
  obtain ⟨R,hR⟩ := curvature_joint_limit hw hT ha hs e hz
  have ht := hR.eventually (gt_mem_nhds (lt_add_one R))
  obtain ⟨J,hJ,L,hL,hjl⟩ := Filter.mem_prod_iff.mp ht
  obtain ⟨s,hs',hjs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hJ
  have hxl : i.val ⁻¹' L ∈ 𝓝 x := (i.val.continuousAt hx').preimage_mem_nhds (hiz.symm ▸ hL)
  obtain ⟨W,hW,hWo,hWx⟩ := mem_nhds_iff.mp (inter_mem (i.val.open_source.mem_nhds hx') hxl)
  have hk : IsCompact ((univ : Set X) ×ˢ Icc 0 s) := isCompact_univ.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
    ((continuousOn_riemannNorm hw).mono (fun _ hp ↦ ⟨hp.1,hp.2.1,hp.2.2.trans_lt hs'⟩))
  rw [singularitySet_eq_riemannNorm hw]
  intro h
  apply h.2
  refine ⟨W,hWx,hWo,max 1 (max B (R+1)),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro t ht' p hp
  apply le_trans _ (le_max_right _ _)
  rcases le_or_gt t s with h | h
  · exact ((le_abs_self _).trans (hB (p,t) ⟨mem_univ _,ht'.1,h⟩)).trans (le_max_left _ _)
  · obtain ⟨hp₁,hp₂⟩ := hW hp
    have hcurv : curvatureNorm (w t) i (i.val p) < R + 1 :=
      hjl (a := (t,i.val p)) ⟨hjs ⟨h,ht'.2⟩,hp₂⟩
    rw [← riemannNorm_apply (hw.2.2.choose t ht') i (i.val.map_source hp₁),
      i.val.left_inv hp₁] at hcurv
    exact hcurv.le.trans (le_max_right _ _)

end KAWA
