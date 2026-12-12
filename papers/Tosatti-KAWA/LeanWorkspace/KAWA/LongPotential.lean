module

public import LeanWorkspace.KAWA.NormalizedFlow
public import LeanWorkspace.KAWA.ScalarApplication
public import LeanWorkspace.KAWA.MetricEquivalence
public import LeanWorkspace.KAWA.Pluriharmonic
import Mathlib.Tactic.Linarith

/-! # Potentials spanning all finite windows of a long-time solution -/

public section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "M(" m ")" => Matrix (Fin m) (Fin m) ℂ
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ}

open scoped ComplexOrder MatrixOrder
variable {χ : ↥(closedForms n X)} {ε S : ℝ} {u : X → ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯

theorem long_flow_potential (hw : IsKahlerRicciFlowOn w₀ w ⊤) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) :
    ∃ φ : ℝ → FunR, φ 0 = 0 ∧ ∀ T : ℝ, 0 < T →
      SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
      ∀ t ∈ Ico 0 T, w t = w₀ + t • χ + ddC n X (φ t) ∧ IsKahler (w t) ∧
        ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x) (kahlerLog (w t) Ω x) (Ico 0 T) t := by
  have ex (t : ℝ) : ∃ f : FunR, ∀ x : X, 0 ≤ t →
      f x = ∫ s in (0 : ℝ)..t, kahlerLog (w s) Ω x := by
    by_cases ht : 0 ≤ t
    · have h := hw (t+1) (by linarith) le_top
      exact ⟨_,fun x _ ↦ flowPotential_apply h.1 h.2.2.choose Ω ⟨ht,by linarith⟩ x⟩
    · exact ⟨0,fun _ h ↦ (ht h).elim⟩
  choose φ hφ using ex
  refine ⟨φ,?_,?_⟩
  · ext x
    rw [hφ _ _ le_rfl,intervalIntegral.integral_same]
    rfl
  intro T hT
  have h := hw T hT le_top
  let f := flowPotential h.1 h.2.2.choose Ω
  have eq (t : ℝ) (ht : t ∈ Ico 0 T) : φ t = f t := by
    ext x
    exact (hφ _ _ ht.1).trans (flowPotential_apply h.1 h.2.2.choose Ω ht x).symm
  constructor
  · intro e t z ht hz
    obtain ⟨G,hG,he⟩ := flowPotential_smooth h.1 h.2.2.choose Ω e t z ht hz
    refine ⟨G,hG,?_⟩
    filter_upwards [self_mem_nhdsWithin,he] with p hp hp'
    rw [eq _ hp.1]
    exact hp'
  · intro t ht
    refine ⟨?_,h.2.2.choose t ht,fun x ↦ ?_⟩
    · rw [eq _ ht]
      exact h.potential_form Ω hχ ht
    · exact (flowPotential_deriv h.1 h.2.2.choose Ω ht x).congr
        (fun s hs ↦ congrArg (fun g : FunR ↦ g x) (eq s hs))
        (congrArg (fun g : FunR ↦ g x) (eq t ht))

theorem kahlerLog_smul (hb : IsKahler b) {a : ℝ} (ha : 0 < a) (Ω : PositiveVolume n X) (x : X) :
    kahlerLog (a • b) Ω x = kahlerLog b Ω x + n * Real.log a := by
  have h := kahlerVolume_log_ratio_smul hb ha x
  rw [volumeLogRatio_sub _ _ Ω,← kahlerLog_eq (hb.smul ha) Ω,← kahlerLog_eq hb Ω] at h
  linarith only [h]

omit [T2Space X] [CompactSpace X] in
theorem ddC_affine (a c : ℝ) (g : FunR) :
    ddC n X (a • g + ContMDiffMap.const c) = a • ddC n X g := by
  rw [map_add,map_smul,ddC_zero_of_locally_constant (n := n) (X := X) (ContMDiffMap.const c) (fun _ ↦ Eventually.of_forall fun _ ↦ rfl),
    add_zero]

omit [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ, V(n)) ω X] in
theorem smooth_scalar_change_time {φ : ℝ → FunR} {a c g : ℝ → ℝ}
    (hφ : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) S)
    (ha : ∀ t ∈ Ico 0 T, ContDiffAt ℝ ∞ a t) (hc : ∀ t ∈ Ico 0 T, ContDiffAt ℝ ∞ c t)
    (hg : ∀ t ∈ Ico 0 T, ContDiffAt ℝ ∞ g t) (hm : MapsTo g (Ico 0 T) (Ico 0 S)) :
    SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ a p.2 * φ (g p.2) p.1 + c p.2) T := by
  intro e t z ht hz
  let F := fun p : ℝ × V(n) ↦ (g p.1,p.2)
  obtain ⟨G,hG,he⟩ := hφ e _ _ (hm ht) hz
  have hF : ContDiffAt ℝ ∞ F (t,z) :=
    ((hg t ht).comp (t,z) contDiffAt_fst).prodMk contDiffAt_snd
  have hmap : MapsTo F (Ico 0 T ×ˢ e.val.target) (Ico 0 S ×ˢ e.val.target) :=
    fun _ hx ↦ ⟨hm hx.1,hx.2⟩
  have htend := hF.continuousAt.continuousWithinAt.tendsto_nhdsWithin hmap
  refine ⟨fun p ↦ a p.1 * G (F p) + c p.1,
    (((ha t ht).comp (t,z) contDiffAt_fst).mul (hG.comp (t,z) hF)).add
      ((hc t ht).comp (t,z) contDiffAt_fst),?_⟩
  filter_upwards [htend.eventually he] with p hp
  exact congrArg (fun d ↦ a p.1 * d + c p.1) hp

end KAWA
