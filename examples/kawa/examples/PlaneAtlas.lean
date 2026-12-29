module

public import RuledProjective
import Mathlib.Tactic.FinCases

/-!
# The projective plane in the quotient topology

Use the three usual affine charts, ordered by which of X,Y,Z is nonzero.
The remaining homogeneous coordinates occur in their original order.
-/

public section
noncomputable section
namespace KAWA.Plane
open Set Projectivization Filter
open scoped LinearAlgebra.Projectivization Topology Manifold ContDiff
local notation "V" => (Fin 2 → ℂ)
local notation "W" => (Fin 3 → ℂ)
local notation "Q" => ℙ ℂ (Fin 2 → ℂ)
local notation "R" => ℙ ℂ (Fin 3 → ℂ)
local notation "P" => OnePoint ℂ
local notation "U" => (Fin 1 → ℂ)
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

abbrev Space := ℙ ℂ (Fin 3 → ℂ)

instance instT2 : T2Space Space := Ruled.projective_t2

instance instCompact : CompactSpace Space := Ruled.projective_compact 3

/-- The two indices remaining after deletion of the pivot, in increasing order. -/
@[expose] def entry (i : Fin 3) : Fin 2 → Fin 3 := ![![1,2],![0,2],![0,1]] i

/-- Homogeneous representative normalized to have ith entry one. -/
@[expose] def lift (i : Fin 3) (z : V) : W :=
  ![![1,z 0,z 1],![z 0,1,z 1],![z 0,z 1,1]] i

theorem lift_pivot (i : Fin 3) (z : V) : lift i z i = 1 := by fin_cases i <;> rfl

theorem lift_ne (i : Fin 3) (z : V) : lift i z ≠ 0 := by
  intro h
  have he := congrFun h i
  rw [lift_pivot] at he
  exact one_ne_zero he

theorem lift_entry (i : Fin 3) (z : V) (k : Fin 2) : lift i z (entry i k) = z k := by
  fin_cases i <;> fin_cases k <;> rfl

@[expose] def coords (i : Fin 3) (p : Space) : V :=
  fun k ↦ Ruled.ratio (entry i k) i p

theorem lift_coords (i : Fin 3) (p : Space) (hp : p.rep i ≠ 0) :
    lift i (coords i p) = (p.rep i)⁻¹ • p.rep := by
  ext k : 1
  fin_cases i <;> fin_cases k <;>
    simp [lift,coords,entry,Ruled.ratio,div_eq_mul_inv,mul_comm] at hp ⊢ <;> field_simp

theorem coords_mk (i : Fin 3) (v : W) (h : v ≠ 0) :
    coords i (mk ℂ v h) = fun k ↦ v (entry i k) / v i :=
  funext fun _ ↦ Ruled.ratio_mk _ _ _ _

theorem lift_smooth (i k : Fin 3) : ContDiff ℂ ω (fun z ↦ lift i z k) := by
  fin_cases i <;> fin_cases k <;> simp [lift] <;> fun_prop

@[expose] def affine (i : Fin 3) : OpenPartialHomeomorph Space V where
  toFun := coords i
  invFun z := mk ℂ (lift i z) (lift_ne i z)
  source := {p | p.rep i ≠ 0}
  target := univ
  map_source' _ _ := trivial
  map_target' z _ := (Ruled.rep_ne_mk i _ _).mpr (by rw [lift_pivot];exact one_ne_zero)
  left_inv' p hp := by
    refine Eq.trans ?_ (mk_rep p)
    exact (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨_,(lift_coords i p hp).symm⟩
  right_inv' z _ := by
    rw [coords_mk]
    ext k : 1
    rw [lift_entry,lift_pivot,div_one]
  open_source := Ruled.open_nonvanishing i
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro p hp
    exact (continuousAt_pi.mpr fun k ↦ Ruled.continuousAt_ratio (entry i k) i p hp).continuousWithinAt
  continuousOn_invFun :=
    (continuous_mk (continuous_pi fun k ↦ (lift_smooth i k).continuous) (lift_ne i)).continuousOn

theorem cover (p : Space) : ∃ i, p.rep i ≠ 0 := Function.ne_iff.mp p.rep_ne_zero

instance instCharted : ChartedSpace V Space where
  atlas := range affine
  chartAt p := affine (cover p).choose
  mem_chart_source p := (cover p).choose_spec
  chart_mem_atlas _ := ⟨_,rfl⟩

@[expose] def chart (i : Fin 3) : Chart 2 Space := ⟨affine i,i,rfl⟩

theorem chart_cases (e : Chart 2 Space) : ∃ i, e = chart i := by
  obtain ⟨i,hi⟩ := e.property
  exact ⟨i,Subtype.ext hi.symm⟩

theorem target_eq (e : Chart 2 Space) : e.val.target = univ := by
  obtain ⟨i,rfl⟩ := chart_cases e
  rfl

theorem source_iff (i : Fin 3) (p : Space) :
    p ∈ (chart i).val.source ↔ p.rep i ≠ 0 := Iff.rfl

theorem chart_symm (i : Fin 3) (z : V) :
    (chart i).val.symm z = mk ℂ (lift i z) (lift_ne i z) := rfl

theorem overlap (i k : Fin 3) (z : V) :
    (chart i).val.symm z ∈ (chart k).val.source ↔ lift i z k ≠ 0 :=
  Ruled.rep_ne_mk k _ _

theorem transition (i k : Fin 3) (z : V) :
    (chart k).val ((chart i).val.symm z) = fun m ↦ lift i z (entry k m) / lift i z k :=
  coords_mk k _ _

theorem achart_zero (i : Fin 3) : achart V ((chart i).val.symm 0) = chart i := by
  let p := (chart i).val.symm 0
  have ht (k : Fin 3) (h : p.rep k ≠ 0) : k = i := by
    have hn := (overlap i k 0).mp h
    fin_cases i <;> fin_cases k <;> first | rfl | exact False.elim (hn rfl)
  exact congrArg chart (ht _ (cover p).choose_spec)

theorem transition_smooth (i k : Fin 3) (z : V)
    (h : (chart i).val.symm z ∈ (chart k).val.source) :
    ContDiffAt ℂ ω ((chart k).val ∘ (chart i).val.symm) z := by
  simp only [Function.comp_def,transition]
  exact contDiffAt_pi.mpr fun m ↦ (lift_smooth i (entry k m)).contDiffAt.div
    (lift_smooth i k).contDiffAt ((overlap i k z).mp h)

instance instManifold : IsManifold 𝓘(ℂ,V) ω Space := by
  apply isManifold_of_contDiffOn
  intro e f he hf z hz
  obtain ⟨i,rfl⟩ := he
  obtain ⟨k,rfl⟩ := hf
  exact (transition_smooth i k z hz.1.2).contDiffWithinAt

instance instPathConnected : PathConnectedSpace Space := by
  let p : Space := mk ℂ ![1,1,1] (by simp)
  have hp (e : Chart 2 Space) : p ∈ e.val.source := by
    obtain ⟨i,rfl⟩ := chart_cases e
    rw [source_iff]
    exact (Ruled.rep_ne_mk i _ _).mpr (by fin_cases i <;> exact one_ne_zero)
  have hj (x : Space) : Joined x p := by
    let e := achart V x
    have hc : Continuous e.val.symm := by
      simpa only [target_eq,continuousOn_univ] using e.val.continuousOn_symm
    have ha := (PathConnectedSpace.joined (e.val x) (e.val p)).map hc
    rwa [e.val.left_inv (mem_chart_source _ _),e.val.left_inv (hp e)] at ha
  exact ⟨⟨p⟩,fun x y ↦ (hj x).trans (hj y).symm⟩

instance instSecondCountable : SecondCountableTopology Space :=
  ChartedSpace.secondCountable_of_sigmaCompact V Space

end KAWA.Plane
