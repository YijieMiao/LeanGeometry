module

public import LeanGeometry.KahlerRicciFlow.HeatApproximation
import all LeanGeometry.KahlerRicciFlow.TimeGraph
import all LeanGeometry.KahlerRicciFlow.HeatFreezing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-!
# The zero-dimensional linear parabolic problem

The trace term vanishes and each spatial point is isolated. Integrating
the prescribed forcing constructs a solution in the actual graph norm.
On the unit interval both Schauder inequalities have constant one.
-/

public section
namespace KAWA
open Set Filter LeanGeometry
open scoped Topology Matrix.Norms.Elementwise BoundedContinuousFunction

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1800000

local notation "J" => Icc (0 : ℝ) 1
local notation "clip" => (projIcc (0 : ℝ) 1 zero_le_one)
local notation "V" => (Fin 0 → ℂ)
local notation "M" => Matrix (Fin 0) (Fin 0) ℂ
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 0 → ℂ) X]
  {s : Finset X} {e : X → Chart 0 X} {K U : X → Set (Fin 0 → ℂ)} {α : ℝ}
local notation "G" => (chartForcing s e K α)
local notation "D" => (potentialDomain s e K U α)
local notation "P" => ChartPoints s K
local notation "W" => ((X × ↥J) →ᵇ ℝ)
local notation "D₁" => (V →L[ℝ] ℝ)
local notation "D₂" => (V →L[ℝ] D₁)

private theorem primitive_norm_le {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C)
    (t : ↥J) : ‖∫ r in (0 : ℝ)..t.val, f r‖ ≤ C := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) (fun r _ ↦ h r)).trans ?_
  rw [sub_zero, abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_right hC t.property.2

private theorem prod_norm_of_zero_tail {A B C : Type*} [NormedAddCommGroup A]
    [NormedAddCommGroup B] [NormedAddCommGroup C]
    (x : A × B × C) (h : ‖x.1‖ ≤ ‖x.2.1‖) (hz : x.2.2 = 0) :
    ‖x.2.1‖ = ‖x‖ := by
  rw [Prod.norm_def,Prod.norm_def x.2,hz,norm_zero,max_eq_left (norm_nonneg _),max_eq_right h]

private theorem time_norm_zero_dim
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (u : ↥D) :
    ‖u.val.2.1‖ = ‖u‖ := by
  have h := ((holderGraph.norm_le_iff u.val.2.1 (norm_nonneg _)).mp le_rfl).1
  have hv : ‖u.val.1‖ ≤ ‖u.val.2.1‖ := by
    apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    rintro ⟨x,t⟩
    have h₁ := (time_primitive (u := u.val.1) (v := u.val.2.1) hc hα x).mp (u.property.1 x) t
    refine (congrArg norm h₁).trans_le ?_
    exact primitive_norm_le (norm_nonneg _) (fun r ↦ h (x,clip r)) t
  have hz : u.val.2.2 = 0 := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact BoundedContinuousFunction.ext fun _ ↦ Subsingleton.elim _ _
    · exact BoundedContinuousFunction.ext fun _ ↦ Subsingleton.elim _ _
    · exact funext fun i ↦ Fin.elim0 i
  exact prod_norm_of_zero_tail u.val hv hz

variable [CompactSpace X]

private theorem time_onto_zero_dim
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) :
    Function.Surjective (fun u : ↥D ↦ u.val.2.1) := by
  intro f
  let g := fun (x : X) (t : ℝ) ↦ ∫ r in (0 : ℝ)..t, f.val.1 (x,clip r)
  have hg (x : X) : Continuous (g x) := by
    have ha : Continuous (fun r ↦ f.val.1 (x,clip r)) :=
      (chartForcing_continuous_time hc hα f x).comp continuous_projIcc
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
      (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt).continuousAt
  have hgc : Continuous (fun p : X × ↥J ↦ g p.1 p.2.val) := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨x,t⟩
    obtain ⟨i,_,hx,_⟩ := hc x
    refine ((hg x).comp (continuous_subtype_val.comp continuous_snd)).continuousAt.congr ?_
    filter_upwards [continuous_fst.continuousAt.eventually
      ((e i).val.open_source.eventually_mem hx)] with p hp
    have he : x = p.1 := (e i).val.injOn hx hp (Subsingleton.elim _ _)
    exact congrArg (fun y ↦ g y p.2.val) he
  let v : W := BoundedContinuousFunction.mkOfCompact ⟨_,hgc⟩
  let u : PotentialData s e K U α := (v, f, 0, 0, 0)
  have hu : u ∈ potentialDomain s e K U α := by
    refine ⟨fun x ↦ ?_, fun i t z _ ↦ ?_, fun _ i ↦ Fin.elim0 i⟩
    · exact (time_primitive (u := v) (v := f) hc hα x).mpr (fun _ ↦ rfl)
    have hv : (fun y ↦ v ((e i).val.symm y,t)) =
        (fun _ : V ↦ v ((e i).val.symm z,t)) :=
      funext fun y ↦ congrArg (fun w ↦ v ((e i).val.symm w,t)) (Subsingleton.elim y z)
    change HasFDerivAt (fun y ↦ v ((e i).val.symm y,t)) (jetSlice (0 : JetField s U D₁) i t z) z ∧
      HasFDerivAt (jetSlice (0 : JetField s U D₁) i t) (jetSlice (0 : JetField s U D₂) i t z) z
    have h₁ : jetSlice (0 : JetField s U D₁) i t = 0 := funext fun _ ↦ Subsingleton.elim _ _
    have h₂ : jetSlice (0 : JetField s U D₂) i t = 0 := funext fun _ ↦ Subsingleton.elim _ _
    rw [hv,h₁,h₂]
    exact ⟨hasFDerivAt_const _ _, hasFDerivAt_const _ _⟩
  exact ⟨⟨u,hu⟩,rfl⟩

/-- In dimension zero the heat operator is an isometric isomorphism.
A single inverse works for all arrays of metric coefficients. -/
theorem exists_heat_isometry_zero_dim
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) :
    ∃ F : ↥D ≃ₗᵢ[ℝ] ↥G, ∀ (A : P → M) u p, (F u).val.1 (chartPoint e p) = chartHeat A u p := by
  let T : ↥D →ₗᵢ[ℝ] ↥G := ⟨(potentialTime (s := s) (e := e) (K := K) (U := U) (α := α)).toLinearMap,
    time_norm_zero_dim hc hα⟩
  refine ⟨LinearIsometryEquiv.ofSurjective T (time_onto_zero_dim hc hα), ?_⟩
  intro A u p
  change u.val.2.1.val.1 (chartPoint e p) = chartHeat A u p
  simp [chartHeat, Matrix.trace]

variable (U)

/-- Both graph estimates with constant one and unique solvability for
all forcing terms, including nonzero values at time zero. -/
theorem exists_heat_bounds_zero_dim
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (A : P → M) :
    (∀ u : ↥D, ∀ f : ↥G, (∀ p, chartHeat A u p = f.val.1 (chartPoint e p)) → ‖u‖ ≤ ‖f‖) ∧
    (∀ u v : ↥D, ∀ f : ↥G, (∀ p, chartHeat A u p - chartHeat A v p = f.val.1 (chartPoint e p)) →
      ‖u - v‖ ≤ ‖f‖) ∧
    (∀ f : ↥G, ∃! u : ↥D, ∀ p, chartHeat A u p = f.val.1 (chartPoint e p)) := by
  refine (exists_heat_isometry_zero_dim (U := U) hc hα).elim fun F hF ↦ ?_
  have eq (u : ↥D) (f : ↥G) (h : ∀ p, chartHeat A u p = f.val.1 (chartPoint e p)) : F u = f :=
    sub_eq_zero.mp (separates (α := α) hc (F u - f) fun p ↦
      sub_eq_zero.mpr ((hF A u p).trans (h p)))
  refine ⟨?_,?_,?_⟩
  · intro u f h
    exact (F.norm_map u).symm.trans_le (congrArg norm (eq u f h)).le
  · intro u v f h
    have he : F (u - v) = f := by
      refine (map_sub F u v).trans (sub_eq_zero.mp
        (separates (α := α) hc (F u - F v - f) fun p ↦ ?_))
      exact sub_eq_zero.mpr ((congrArg₂ (· - ·) (hF A u p) (hF A v p)).trans (h p))
    exact (F.norm_map _).symm.trans_le (congrArg norm he).le
  · intro f
    refine ⟨F.symm f, fun p ↦ ?_, fun v hv ↦
      F.injective ((eq v f hv).trans (F.apply_symm_apply f).symm)⟩
    exact (hF A _ p).symm.trans (congrArg (fun y : ↥G ↦ y.val.1 (chartPoint e p))
      (F.apply_symm_apply f))

end KAWA
