module

public import LeanWorkspace.KAWA.GlobalPotential
public import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniqueness of potentials in KAWA Lemma 2.1

A function killed by `ddC` is harmonic on complex lines in each chart.
The maximum principle on disks then gives constancy on each compact
connected component. A clopen indicator gives the converse criterion
for uniqueness up to a single constant. This file treats uniqueness
independently of existence for an exact form.
-/

public section

namespace KAWA

open Set Filter Metric Complex InnerProductSpace Laplacian
open scoped Manifold ContDiff Topology

local notation "V(" m ")" => (Fin m → ℂ)

variable {n : ℕ}

/-- Second derivatives along an affine complex line, over the reals. -/
theorem second_deriv_affine_line {g : V(n) → ℝ} (a v : V(n)) {z : ℂ}
    (hg : ContDiffAt ℝ 2 g (a + z • v)) (u w : ℂ) :
    fderiv ℝ (fderiv ℝ (fun t : ℂ ↦ g (a + t • v))) z u w =
      fderiv ℝ (fderiv ℝ g) (a + z • v) (u • v) (w • v) := by
  let L : ℂ →L[ℝ] V(n) := (ContinuousLinearMap.id ℝ ℂ).smulRight v
  let F : ℂ → V(n) := fun t ↦ a + t • v
  have hF (y : ℂ) : HasFDerivAt F L y := L.hasFDerivAt.const_add a
  have hd := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have hc := (hd.comp z (hF z)).clm_comp (hasFDerivAt_const L z)
  have he : fderiv ℝ (g ∘ F) =ᶠ[𝓝 z] fun t ↦ (fderiv ℝ g (F t)).comp L := by
    filter_upwards [(hF z).continuousAt.tendsto.eventually
      (hg.eventually (by simp))] with t ht
    exact ((ht.differentiableAt two_ne_zero).hasFDerivAt.comp t (hF t)).fderiv
  change fderiv ℝ (fderiv ℝ (g ∘ F)) z u w = _
  rw [(hc.congr_of_eventuallyEq he).fderiv]
  simp only [ContinuousLinearMap.comp_zero, zero_add]
  rfl

/-- The ordinary plane Laplacian on the line equals twice the evaluation
of the real two-form on the line's oriented tangent pair. -/
theorem laplacian_affine_line {g : V(n) → ℝ} (a v : V(n)) {z : ℂ}
    (hg : ContDiffAt ℝ 2 g (a + z • v)) :
    (Δ (fun t : ℂ ↦ g (a + t • v))) z =
      2 * extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ g y)) (a + z • v) ![v, I • v] := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane, extDeriv_dC_apply_I hg, dotProduct_leviMatrix]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    second_deriv_affine_line a v hg, one_smul, leviValue]
  ring

/-- On a disk a real harmonic function attaining its maximum at the
center is constant. Use the exponential of a holomorphic lift. -/
theorem harmonic_disk_maximum {f : ℂ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : HarmonicOnNhd f (ball 0 R)) (hm : IsMaxOn f (ball 0 R) 0)
    {z : ℂ} (hz : z ∈ ball 0 R) : f z = f 0 := by
  obtain ⟨F, hF, he⟩ := hf.exists_analyticOnNhd_ball_re_eq
  have h₀ : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hre : ∀ w ∈ ball (0 : ℂ) R, (F w).re = f w := fun _ hw ↦ he hw
  have hmax : IsMaxOn (norm ∘ fun w ↦ exp (F w)) (ball 0 R) 0 := by
    intro y hy
    change ‖exp (F y)‖ ≤ ‖exp (F 0)‖
    simp only [norm_exp, hre _ hy, hre _ h₀, Real.exp_le_exp]
    exact hm hy
  have h := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_ball (0 : ℂ) R).isPreconnected isOpen_ball
    hF.differentiableOn.cexp h₀ hmax hz
  apply Real.exp_injective
  simpa only [Function.comp_apply, Function.const_apply, norm_exp, hre _ hz, hre _ h₀] using h

/-- Local strong maximum principle for a smooth real potential with
vanishing complex Hessian on an open coordinate domain. -/
theorem pluriharmonic_local_max {g : V(n) → ℝ} {s : Set V(n)} (hs : IsOpen s)
    (hg : ∀ x ∈ s, ContDiffAt ℝ 2 g x)
    (hd : ∀ x ∈ s, extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ g y)) x = 0)
    {a : V(n)} (ha : a ∈ s) (hm : IsLocalMax g a) :
    ∀ᶠ b in 𝓝 a, g b = g a := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hs.mem_nhds ha) (show {x | g x ≤ g a} ∈ 𝓝 a from hm))
  filter_upwards [ball_mem_nhds a (half_pos hr)] with b hb
  let v := b - a
  let F : ℂ → V(n) := fun t ↦ a + t • v
  have hF : ∀ t ∈ ball (0 : ℂ) 2, F t ∈ ball a r := by
    intro t ht
    have hv : ‖v‖ < r / 2 := by simpa only [mem_ball, dist_eq_norm, v] using hb
    have ht' : ‖t‖ < 2 := by simpa using ht
    rw [mem_ball, dist_eq_norm]
    simp only [F, add_sub_cancel_left, norm_smul]
    exact (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ht'.le hv
      (norm_nonneg v) zero_lt_two).trans_eq (by ring)
  have hf : HarmonicOnNhd (g ∘ F) (ball 0 2) := by
    intro z hz
    refine ⟨(hg _ (hsub (hF z hz)).1).comp z ?_, ?_⟩
    · dsimp [F]
      fun_prop
    · filter_upwards [isOpen_ball.eventually_mem hz] with t ht
      have hx := (hsub (hF t ht)).1
      change (Δ (fun w : ℂ ↦ g (a + w • v))) t = 0
      rw [laplacian_affine_line a v (hg _ hx), hd _ hx]
      simp
  have hmax : IsMaxOn (g ∘ F) (ball 0 2) 0 := by
    intro z hz
    change g (F z) ≤ g (a + (0 : ℂ) • v)
    rw [zero_smul, add_zero]
    exact (hsub (hF z hz)).2
  have h := harmonic_disk_maximum zero_lt_two hf hmax (z := 1) (by norm_num)
  simpa [F, v] using h

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X]

/-- The strong maximum principle in the kernel of `ddC`. -/
theorem eventually_eq_of_ddC_zero_of_local_max
    (φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯) (hφ : ddC n X φ = 0)
    {x : X} (hm : IsLocalMax φ x) : ∀ᶠ y in 𝓝 x, φ y = φ x := by
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have ht := e.val.map_source hx
  have hmx : IsLocalMax (φ ∘ e.val.symm) (e.val x) := by
    have h := (e.val.continuousAt_symm ht).tendsto
    rw [e.val.left_inv hx] at h
    change ∀ᶠ z in 𝓝 (e.val x), φ (e.val.symm z) ≤ φ (e.val.symm (e.val x))
    rw [e.val.left_inv hx]
    exact h.eventually (show ∀ᶠ y in 𝓝 x, φ y ≤ φ x from hm)
  have hzero : ∀ z ∈ e.val.target,
      extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ (φ ∘ e.val.symm) y)) z = 0 := by
    intro z hz
    rw [← ddC_apply φ e hz, hφ]
    rfl
  have he := pluriharmonic_local_max e.val.open_target
    (fun _ hz ↦ (smooth_in_chart φ e hz).of_le (by simp)) hzero ht hmx
  filter_upwards [e.val.open_source.eventually_mem hx,
    (e.val.continuousAt hx).tendsto.eventually he] with y hy hy'
  simpa only [Function.comp_apply, e.val.left_inv hx, e.val.left_inv hy] using hy'

section Compact

variable [CompactSpace X]

/-- A pluriharmonic function is constant on each connected component. -/
theorem constant_on_component_of_ddC_zero
    (φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯) (hφ : ddC n X φ = 0)
    (x : X) : ∃ c : ℝ, ∀ y ∈ connectedComponent x, φ y = c := by
  let : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace V(n) X
  have hc : IsCompact (connectedComponent x) := isClosed_connectedComponent.isCompact
  obtain ⟨p, hp, hm⟩ := hc.exists_isMaxOn ⟨x, mem_connectedComponent⟩
    φ.contMDiff.continuous.continuousOn
  let S := connectedComponent x ∩ {y | φ y = φ p}
  have hS : IsClopen S := by
    refine ⟨isClosed_connectedComponent.inter
      (isClosed_eq φ.contMDiff.continuous continuous_const), isOpen_iff_mem_nhds.mpr ?_⟩
    intro y hy
    have hmax : IsMaxOn φ (connectedComponent x) y := by
      intro z hz
      exact le_trans (hm hz) hy.2.ge
    have hlocal := hmax.isLocalMax (isOpen_connectedComponent.mem_nhds hy.1)
    exact inter_mem (isOpen_connectedComponent.mem_nhds hy.1)
      ((eventually_eq_of_ddC_zero_of_local_max φ hφ hlocal).mono fun _ hk ↦ hk.trans hy.2)
  have hsub : connectedComponent p ⊆ S := hS.connectedComponent_subset ⟨hp, rfl⟩
  rw [← connectedComponent_eq hp] at hsub
  exact ⟨φ p, fun _ hy ↦ (hsub hy).2⟩

/-- The uniqueness assertion of Lemma 2.1, component by component. -/
theorem potential_unique_on_component
    (φ ψ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯)
    (h : ddC n X φ = ddC n X ψ) (x : X) :
    ∃ c : ℝ, ∀ y ∈ connectedComponent x, φ y = ψ y + c := by
  obtain ⟨c, hc⟩ := constant_on_component_of_ddC_zero (φ - ψ) (by rw [map_sub, h, sub_self]) x
  refine ⟨c, fun y hy ↦ ?_⟩
  have he : φ y - ψ y = c := hc y hy
  exact sub_eq_iff_eq_add'.mp he

/-- On a connected compact complex manifold one constant suffices. -/
theorem potential_unique [PreconnectedSpace X]
    (φ ψ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯)
    (h : ddC n X φ = ddC n X ψ) :
    ∃ c : ℝ, ∀ y : X, φ y = ψ y + c := by
  cases isEmpty_or_nonempty X with
  | inl hX => exact ⟨0, fun y ↦ (hX.false y).elim⟩
  | inr hX =>
    obtain ⟨x⟩ := hX
    obtain ⟨c, hc⟩ := potential_unique_on_component φ ψ h x
    rw [PreconnectedSpace.connectedComponent_eq_univ] at hc
    exact ⟨c, fun y ↦ hc y (mem_univ _)⟩

end Compact

/-- Conversely, every locally constant potential is killed by `ddC`. -/
theorem ddC_zero_of_locally_constant
    (φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯)
    (h : ∀ x, ∀ᶠ y in 𝓝 x, φ y = φ x) :
    ddC n X φ = 0 := by
  apply Subtype.ext
  change (ddC n X φ).val = (0 : RawForm n X)
  funext e z
  by_cases hz : z ∈ e.val.target
  · have he : φ ∘ e.val.symm =ᶠ[𝓝 z] fun _ ↦ φ (e.val.symm z) :=
      (e.val.continuousAt_symm hz).tendsto.eventually (h _)
    have hd := ((he.fderiv (𝕜 := ℝ)).fun_comp (dC (Fin n))).extDeriv_eq
    rw [ddC_apply φ e hz, ← Function.comp_def (dC (Fin n)), hd]
    simp [extDeriv, Function.comp_def]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V(n) ℝ (n := 1))
  · exact (ddC n X φ).property.1 e z hz

/-- On every disconnected complex manifold, including compact ones, a
nontrivial clopen indicator and zero have equal `ddC` but do not differ
by a single constant. -/
theorem potential_nonunique_of_not_preconnected (h : ¬ PreconnectedSpace X) :
    ∃ φ ψ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯,
      ddC n X φ = ddC n X ψ ∧ ¬ ∃ c : ℝ, ∀ y : X, φ y = ψ y + c := by
  classical
  rw [preconnectedSpace_iff_clopen] at h
  push Not at h
  obtain ⟨s, hs, hne, hnu⟩ := h
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr hnu
  let g : X → ℝ := fun z ↦ if z ∈ s then 1 else 0
  have hg (z : X) : ∀ᶠ w in 𝓝 z, g w = g z := by
    by_cases hz : z ∈ s
    · filter_upwards [hs.isOpen.eventually_mem hz] with w hw
      simp only [g, ite_eq_left hz, ite_eq_left hw]
    · filter_upwards [hs.isClosed.isOpen_compl.eventually_mem hz] with w hw
      simp only [g, ite_eq_right hz, ite_eq_right (show w ∉ s from hw)]
  let φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨g, fun z ↦ (contMDiffAt_const (c := g z)).congr_of_eventuallyEq (hg z)⟩
  refine ⟨φ, 0, (ddC_zero_of_locally_constant φ hg).trans (map_zero _).symm, ?_⟩
  rintro ⟨c, hc⟩
  have hx' : g x = 0 + c := hc x
  have hy' : g y = 0 + c := hc y
  have he := hx'.trans hy'.symm
  simp only [g, ite_eq_left hx, ite_eq_right (show y ∉ s from hy), one_ne_zero] at he

variable (n X) in
/-- Sharp form of the connectedness qualification in the uniqueness
clause, allowing the empty manifold as a vacuous case. -/
theorem potential_unique_iff_preconnected [CompactSpace X] :
    (∀ φ ψ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯,
      ddC n X φ = ddC n X ψ → ∃ c : ℝ, ∀ y : X, φ y = ψ y + c) ↔ PreconnectedSpace X := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨φ, ψ, he, hc⟩ := potential_nonunique_of_not_preconnected (n := n) hn
    exact hc (h φ ψ he)
  · intro h
    exact potential_unique

end KAWA
