module

public import ChartHessian
public import EOpen

/-! # Full real Hölder regularity of the Hessian on a terminal slice -/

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

open DifferentialGeometry.Analysis.Schauder KAWA.Cutoff
local notation "EU" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-- The full real Hessian is locally Hölder in some chart around every
point, in the standard real and imaginary Euclidean coordinates. -/
@[expose] def LocallyHolderHessian (n : ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (a : ℝ≥0) (f : X → ℝ) : Prop :=
  ∀ x : X, ∃ j : Chart n X, x ∈ j.val.source ∧
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0,
      let L := realCoordinates n
      let B := Metric.closedBall (L.symm (j.val x)) r
      MapsTo L B j.val.target ∧
        HolderOnWith C a (fderiv ℝ (fderiv ℝ (fun z ↦ f (j.val.symm (L z))))) B

private theorem holder_slice {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] {z : E} {r M α : ℝ≥0}
    {f : ParabolicPoint E → W} (h : Controlled α M (cylinder z r 1) f) :
    HolderOnWith M α (fun u ↦ f (parabolicPoint 1 u)) (Metric.closedBall z (r:ℝ)) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) :=
    right_mem_Icc.mpr zero_le_one
  intro u hu v hv
  have eq : edist (parabolicPoint (1:ℝ) u) (parabolicPoint 1 v) = edist u v := by
    simp [edist_dist,dist_parabolicPoint]
  have hh := h.2.edist_le
    ⟨parabolicPoint (1:ℝ) u, h1,hu⟩ ⟨parabolicPoint (1:ℝ) v, h1,hv⟩
  simp only [Subtype.edist_eq,eq] at hh
  exact hh

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
/-- Restrict the real interior estimate to the terminal slice. This
controls all real second derivatives, including the pure ones. -/
theorem terminal_hessian [NeZero n] (α : ℝ≥0) (ha : 0 < α) (hl : α < 1)
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (w : ↥(potentialDomain s e K U (α : ℝ))) :
    LocallyHolderHessian n α (fun x ↦ w.val.1 (x,τ)) := by
  intro x
  have ht : (fun x ↦ w.val.1 (x,τ)) = (fun x ↦ potentialValue w (x,1)) := by
    funext y
    unfold potentialValue
    dsimp only
    rw [projIcc_of_mem _ (right_mem_Icc.mpr zero_le_one)]
  rw [ht]
  refine (hc x).elim fun j h ↦ ?_
  obtain ⟨hj,hx,hy⟩ := h
  let i : ↥s := ⟨j,hj⟩
  let L := realCoordinates n
  let z := L.symm ((e i).val x)
  have hn : K i ∈ 𝓝 (L z) := by
    rw [show L z = (e i).val x from L.apply_symm_apply _]
    exact mem_interior_iff_mem_nhds.mp hy
  have hu : L ⁻¹' K i ∈ 𝓝 z := L.continuous.continuousAt.preimage_mem_nhds hn
  obtain ⟨b,hb,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  let R : ℝ≥0 := ⟨b,hb.le⟩
  have hm : MapsTo L (Metric.closedBall z (R : ℝ)) (K i) := fun _ h ↦ hsub h
  obtain ⟨r,hr,hrR⟩ := exists_between (show 0 < R from NNReal.coe_pos.mp hb)
  refine (exists_chart_real_jets (e := e) L ha hl ho hk i z hrR hm).elim fun M hM ↦ ?_
  refine ⟨e i,hx,r,NNReal.coe_pos.mpr hr,M * ‖w‖₊,?_,?_⟩
  · exact (hm.mono_left (Metric.closedBall_subset_closedBall
      (NNReal.coe_le_coe.mpr hrR.le))).mono_right (hK i).2
  exact holder_slice (hM w).2

end KAWA.Elliptic
