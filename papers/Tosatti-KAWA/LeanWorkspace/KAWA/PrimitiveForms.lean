module

public import LeanWorkspace.KAWA.ParameterIntegral
public import LeanWorkspace.KAWA.VolumeRicci
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Time integrals of smooth spatial functions and fundamental theorem on [0,T) -/

public section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]

variable {T : ℝ}

theorem primitive_interval {t : ℝ} (ht : t ∈ Ico 0 T) : uIcc 0 t ⊆ Ico 0 T := by
  rw [uIcc_of_le ht.1]
  exact fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩

/-- Integration and differentiation on [0,T), in particular for the Banach
space of values of alternating forms. No extension is assumed at zero. -/
theorem hasDerivWithinAt_ico_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (u g : ℝ → E) (hg : ContinuousOn g (Ico 0 T)) :
    (∀ t ∈ Ico 0 T, HasDerivWithinAt u (g t) (Ico 0 T) t) ↔
      ∀ t ∈ Ico 0 T, u t - u 0 = ∫ s in (0 : ℝ)..t, g s := by
  constructor
  · intro hu t ht
    have hsub : Icc 0 t ⊆ Ico 0 T := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (fun s hs ↦ (hu s (hsub hs)).continuousWithinAt.mono hsub) ?_
      (hg.mono (primitive_interval ht)).intervalIntegrable
    intro s hs
    exact (hu s ⟨hs.1.le, hs.2.trans ht.2⟩).hasDerivAt (Ico_mem_nhds hs.1 (hs.2.trans ht.2))
  · intro hu t ht
    obtain ⟨b, hb, hbT⟩ := exists_between ht.2
    let G := fun s ↦ g (min (max 0 s) b)
    have hG : Continuous G := hg.comp_continuous
      ((continuous_const.max continuous_id).min continuous_const)
      (fun _ ↦ ⟨le_min (le_max_left _ _) (ht.1.trans hb.le), (min_le_right _ _).trans_lt hbT⟩)
    have he (s : ℝ) (hs : s ∈ Icc 0 b) : G s = g s := by
      simp only [G, max_eq_right hs.1, min_eq_left hs.2]
    have hd := intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 t)
      (hG.stronglyMeasurableAtFilter _ _) hG.continuousAt
    rw [he t ⟨ht.1, hb.le⟩] at hd
    refine (hd.add_const (u 0)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with r hr hr'
    rw [← sub_eq_iff_eq_add, hu r hr]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr.1]
    exact fun s hs ↦ (he s ⟨hs.1, hs.2.trans (le_of_lt hr')⟩).symm

variable [IsManifold 𝓘(ℂ, V(n)) ω X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯
variable {f : X × ℝ → ℝ}
variable (hs : ∀ t ∈ Ico 0 T, ContMDiff 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (fun x ↦ f (x,t)))
    (hc : ∀ (e : Chart n X) (k : ℕ), ContinuousOn (fun p : ℝ × V(n) ↦
      iteratedFDeriv ℝ k (fun y ↦ f (e.val.symm y, p.1)) p.2) (Ico 0 T ×ˢ e.val.target))

include hs in
theorem smooth_slice (e : Chart n X) (s : ℝ) (hs' : s ∈ Ico 0 T) :
    ContDiffOn ℝ ∞ (fun y ↦ f (e.val.symm y, s)) e.val.target :=
  fun _ hz ↦ (smooth_in_chart ⟨_, hs s hs'⟩ e hz).contDiffWithinAt

include hs hc in
theorem smooth_spatialPrimitive (t : ℝ) (ht : t ∈ Ico 0 T) :
    ContMDiff 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (fun x ↦ ∫ s in (0 : ℝ)..t, f (x,s)) := by
  intro x
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ,
    contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  have hx : e.val x ∈ e.val.target := e.val.map_source (mem_chart_source _ _)
  exact (contDiffOn_parameterIntegral (fun s y ↦ f (e.val.symm y,s)) e.val.open_target
    (fun s h ↦ smooth_slice hs e s (primitive_interval ht h)) (fun k ↦
      (hc e k).mono (Set.prod_mono (primitive_interval ht) Subset.rfl))).contDiffAt
        (e.val.open_target.mem_nhds hx)

/-- Extend the family by zero outside the time domain only for type totality. -/
@[expose] noncomputable def spatialPrimitive (t : ℝ) : FunR := by
  classical
  exact if ht : t ∈ Ico 0 T then ⟨_, smooth_spatialPrimitive hs hc t ht⟩ else 0

theorem spatialPrimitive_apply (t : ℝ) (ht : t ∈ Ico 0 T) (x : X) :
    spatialPrimitive hs hc t x = ∫ s in (0 : ℝ)..t, f (x,s) := by
  have he : spatialPrimitive hs hc t = (⟨_, smooth_spatialPrimitive hs hc t ht⟩ : FunR) := by
    unfold spatialPrimitive
    exact dite_eq_left ht
  rw [he]
  rfl

theorem spatialPrimitive_ddC (t : ℝ) (ht : t ∈ Ico 0 T) (e : Chart n X) (z : V(n))
    (hz : z ∈ e.val.target) :
    (ddC n X (spatialPrimitive hs hc t)).val e z =
      ∫ s in (0 : ℝ)..t, localDDC (fun y ↦ f (e.val.symm y,s)) z := by
  have he : spatialPrimitive hs hc t ∘ e.val.symm =
      fun y ↦ ∫ s in (0 : ℝ)..t, f (e.val.symm y,s) :=
    funext fun _ ↦ spatialPrimitive_apply hs hc t ht _
  rw [ddC_apply _ e hz, he]
  exact extDeriv_dC_parameterIntegral (fun s y ↦ f (e.val.symm y,s)) e.val.open_target
    (fun s h ↦ smooth_slice hs e s (primitive_interval ht h))
    (fun k ↦ (hc e k).mono (Set.prod_mono (primitive_interval ht) Subset.rfl)) hz

include hs hc in
theorem localDDC_continuous_time (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) :
    ContinuousOn (fun s ↦ localDDC (fun y ↦ f (e.val.symm y,s)) z) (Ico 0 T) := by
  have h := (hc e 2).comp (continuous_id.prodMk (continuous_const (y := z))).continuousOn
    (s := Ico 0 T) (fun _ ht ↦ ⟨ht,hz⟩)
  apply ((ddCOfHessian n).continuous.comp_continuousOn h).congr
  intro t ht
  exact extDeriv_dC_eq_ddCOfHessian
    (((smooth_slice hs e t ht).contDiffAt (e.val.open_target.mem_nhds hz)).of_le (by simp))

end KAWA
