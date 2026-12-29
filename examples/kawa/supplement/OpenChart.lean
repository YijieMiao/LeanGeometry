module

public import OpenFirst
import all LeanGeometry.Geometry.Kahler.BackgroundCurvature
import all LeanGeometry.KahlerRicciFlow.CalabiCutoff
import all LeanGeometry.KahlerRicciFlow.CalabiLocal
import all LeanGeometry.KahlerRicciFlow.CalabiIntrinsic
import all LeanGeometry.KahlerRicciFlow.InitialJets
import all LeanGeometry.KahlerRicciFlow.FlowClass
import LeanGeometry.KahlerRicciFlow.ShiftJets
import LeanGeometry.Geometry.Kahler.MetricTracePositive
import LeanGeometry.Geometry.Kahler.MetricOrder
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace KAWA.OpenDomain
open Matrix Complex Set Filter
open scoped Manifold ContDiff ENNReal Topology ComplexOrder MatrixOrder Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
  {b g w₀ : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- KAWA 3.11, chart first derivative, for a possibly noncompact domain. -/
theorem chart_derivative_bound_of_comparison [SigmaCompactSpace X] (hb : IsKahler b)
    {U : Set X} (hU : IsOpen U) (e : Chart n X) {L : Set V} (hL : IsCompact L)
    (hs : L ⊆ e.val.target) (hin : ∀ z ∈ L, e.val.symm z ∈ U)
    {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ, ∀ (τ : ℝ≥0∞)
      (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v, Complex.I • v] ≤ (w t).val j z ![v, Complex.I • v] ∧
          (w t).val j z ![v, Complex.I • v] ≤ N * b.val j z ![v, Complex.I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ z ∈ L,
        ‖iteratedFDeriv ℝ 1 ((w t).val e) z‖ ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → ‖iteratedFDeriv ℝ 1 ((w t).val e) z‖ ≤ C ε) := by
  have hk : IsCompact (e.val.symm '' L) := hL.image_of_continuousOn
    (e.val.continuousOn_symm.mono hs)
  have hu : e.val.symm '' L ⊆ U := image_subset_iff.mpr hin
  obtain ⟨B,_,H⟩ := calabiFunction_bound_of_comparison hb hU hk hu hN
  choose C hC using exists_chart_derivative_bound_of_calabiEnergy hb e hL hs hN
  refine ⟨fun ε ↦ C (B / (ε / (1 + ε))),?_⟩
  intro a ha
  obtain ⟨M,hM⟩ := H a ha
  refine ⟨C M,?_⟩
  intro τ w hw hc t ht ht' z hz
  obtain ⟨T,htT,hT⟩ := KAWA.IsKahlerRicciFlowOn.finite_interval ht ht'
  have hlt {s : ℝ} (h : s ∈ Ico 0 T) : ENNReal.ofReal s < τ :=
    (ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt htT.2)).mpr h.2 |>.trans_le hT
  have hf := hw T (ht.trans_lt htT.2) hT
  have hg := hf.2.2.choose t htT
  obtain ⟨hp,ha'⟩ := hM T w hf (fun s h ↦ hc s h.1 (hlt h)) t htT _
    (mem_image_of_mem e.val.symm hz)
  have hup := fun (v : V) ↦ (hc t ht ht' e z (hs hz) (hin z hz) v).2
  have h := fun (P : ℝ) (hp' : calabiFunction hb hg (e.val.symm z) ≤ P) ↦
    hC P _ hg z hz hup ((calabiFunction_apply hb hg e (hs hz)).symm.trans_le hp')
  refine ⟨h M ha', fun ε hε he ↦ h _ ?_⟩
  rw [le_div_iff₀ (by positivity), mul_comm]
  have hmono : ε / (1 + ε) ≤ t / (1 + t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [he]
  exact (mul_le_mul_of_nonneg_right hmono (calabiFunction_nonneg hb hg _)).trans hp

end KAWA.OpenDomain
