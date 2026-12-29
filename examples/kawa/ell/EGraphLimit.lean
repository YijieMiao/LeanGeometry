module

public import EAllCharts
public import YClosure
public import YScale
import Mathlib.Topology.Order.ProjIcc

/-! # The terminal slice of a convergent sequence in the parabolic graph -/

public section
noncomputable section
namespace KAWA.Elliptic
open Filter Set LeanGeometry
open scoped Topology Manifold ContDiff NNReal Matrix.Norms.Elementwise
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 480000
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "G" => (chartForcing s e K a)
local notation "D" => (potentialDomain s e K U a)
local notation "P" => ChartPoints s K
local notation "π" => (chartPoint (s := s) (K := K) e)
local notation "T" => (potentialTime (s := s) (e := e) (K := K) (U := U) (α := a))
local notation "τ" => (Subtype.mk 1 (right_mem_Icc.mpr zero_le_one) : ↥J)
open scoped ComplexOrder
open KAWA.Mass
variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
open KAWA.Yau
open scoped MatrixOrder

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem last_slice (w : ↥D) :
    (fun x ↦ potentialValue w (x,1)) = fun x ↦ w.val.1 (x,τ) := by
  funext x
  unfold potentialValue
  dsimp only
  rw [projIcc_of_mem _ (right_mem_Icc.mpr zero_le_one)]

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem terminal_value_continuous (x : X) :
    Continuous (fun w : ↥D ↦ w.val.1 (x,τ)) :=
  (BoundedContinuousFunction.evalCLM ℝ (x,τ)).continuous.comp continuous_subtype_val.fst

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem terminal_levi_continuous
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) (i : ↥s) (z : V) (hz : z ∈ K i) :
    Continuous (fun y : ↥D ↦ chartLevi (fun x ↦ y.val.1 (x,τ)) (e i) z) := by
  let q : P := ⟨i,⟨(1,z),right_mem_Icc.mpr zero_le_one,hz⟩⟩
  have h := exists_potentialLevi (s := s) (e := e) (K := K) (U := U) (α := a) ho hk
  unfold HasLeviLift at h
  refine h.elim fun B hB ↦ ?_
  have hq : (fun y : ↥D ↦ chartLevi (fun x ↦ y.val.1 (x,τ)) (e i) z) = ⇑(B q) := by
    funext y
    exact ((hB.1 q y).trans (congrArg (fun g ↦ chartLevi g (e i) z) (last_slice y))).symm
  rw [hq]
  exact (B q).continuous

omit [T2Space X] [CompactSpace X] in
/-- Evaluation at the terminal time recovers the pointwise limit, which
is C² in all charts. The Levi matrices converge throughout each closed
measuring patch. -/
theorem graph_limit_chart
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (_hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (_ha : 0 < a) (u : ℕ → FunR) (v : ℕ → ↥D)
    (hv : ∀ i x (t : ↥J), (v i).val.1 (x,t) = t.val * u i x)
    (w : ↥D) (ht : Tendsto v atTop (𝓝 w)) :
    let f := fun x ↦ w.val.1 (x,τ)
    (∀ x, Tendsto (fun i ↦ u i x) atTop (𝓝 (f x))) ∧
    (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (f ∘ j.val.symm) z) ∧
    ∀ i : ↥s, ∀ z ∈ K i, Tendsto (fun m ↦ chartLevi (u m) (e i) z) atTop
      (𝓝 (chartLevi f (e i) z)) := by
  intro f
  have he (m : ℕ) : (fun x ↦ (v m).val.1 (x,τ)) = ⇑(u m) := by
    funext x
    exact (hv m x τ).trans (one_mul _)
  have ho := fun i ↦ (hU i).1
  have hk := fun i ↦ (hU i).2.1
  refine ⟨fun x ↦ ?_,?_,?_⟩
  · exact (((terminal_value_continuous (s := s) (K := K) (U := U) (a := a) (e := e) x).tendsto w).comp
      ht).congr fun m ↦ congrFun (he m) x
  · have hd := potentialValue_contDiffAt hc ho hk w 1 (right_mem_Icc.mpr zero_le_one)
    rw [last_slice] at hd
    exact hd
  intro i z hz
  have hc' := terminal_levi_continuous (a := a) (e := e) ho hk i z hz
  exact ((hc'.tendsto w).comp ht).congr fun m ↦ congrArg (fun g ↦ chartLevi g (e i) z) (he m)

/-- A convergent sequence of terminal slices solves the limiting
logarithmic equation in every chart. The positive limiting multiplier
is recovered from the prescribed densities. -/
theorem graph_path_limit [NeZero n] [ConnectedSpace X] (hp : IsKahler p) (F : FunR)
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < a) (u : ℕ → FunR) (v : ℕ → ↥D)
    (hv : ∀ i x (t : ↥J), (v i).val.1 (x,t) = t.val * u i x)
    (w : ↥D) (ht : Tendsto v atTop (𝓝 w))
    (σ κ : ℕ → ℝ) (hs : ∀ i, σ i ∈ Icc (0 : ℝ) 1) (hk : ∀ i, 0 < κ i)
    (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = κ i * Real.exp (σ i * F x))
    {r : ℝ} (hr : Tendsto σ atTop (𝓝 r)) :
    let f := fun x ↦ w.val.1 (x,τ)
    (∀ x, Tendsto (fun i ↦ u i x) atTop (𝓝 (f x))) ∧
    (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (f ∘ j.val.symm) z) ∧
    ∃ b : ℝ, 0 < b ∧ Tendsto κ atTop (𝓝 b) ∧ ∀ j : Chart n X, ∀ z ∈ j.val.target,
      (metricMatrix p j z + chartLevi f j z).PosDef ∧
      Real.log ((metricMatrix p j z + chartLevi f j z).det.re /
        (metricMatrix p j z).det.re) = r * F (j.val.symm z) - (-Real.log b) := by
  intro f
  have hlim := graph_limit_chart hU hK hc ha u v hv w ht
  obtain ⟨b,hb,hκ,_⟩ := path_scale hp F σ κ u hs hr he
  obtain ⟨C,hC,hbound⟩ := path_matrix_equivalence hp F
  refine ⟨hlim.1,hlim.2.1,b,hb,hκ,positive_slices_global hp hK hc f
    (fun x ↦ r * F x - (-Real.log b)) hlim.2.1 ?_⟩
  intro i z hz
  have hz' := (hK i).2 hz
  let A := metricMatrix p (e i) z
  let B := A + chartLevi f (e i) z
  have hm : Tendsto (fun m ↦ metricMatrix (p + ddC n X (u m)) (e i) z)
      atTop (𝓝 B) := by
    simp_rw [metricMatrix_add, metricMatrix_ddC _ _ hz']
    exact tendsto_const_nhds.add (hlim.2.2 i z hz)
  have hge : C⁻¹ • A ≤ B := ge_of_tendsto hm (Eventually.of_forall fun m ↦
    (hbound _ (hs m) _ (hk m) _ _ (hq m) rfl (he m) (e i) z hz').1)
  have hpos : B.PosDef := by
    have hbase := metricMatrix_posDef (hp.smul (inv_pos.mpr hC)) (e i) hz'
    rw [metricMatrix_smul] at hbase
    have h := hbase.add_posSemidef (Matrix.le_iff.mp hge)
    rwa [add_sub_cancel] at h
  let x := (e i).val.symm z
  have hd : B.det.re / A.det.re = b * Real.exp (r * F x) := by
    have hdet : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.det.re) :=
      Complex.continuous_re.comp continuous_id.matrix_det
    apply tendsto_nhds_unique (((hdet.tendsto _).comp hm).div_const _)
    refine (hκ.mul (hr.mul_const (F x)).rexp).congr ?_
    intro m
    have he' := he m x
    rw [relativeDet_chart hp _ (e i) ((e i).val.map_target hz'), (e i).val.right_inv hz'] at he'
    exact he'.symm
  refine ⟨hpos,?_⟩
  change Real.log (B.det.re / A.det.re) = r * F x - (-Real.log b)
  rw [hd, Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp, sub_neg_eq_add, add_comm]
end KAWA.Elliptic
