module

public import IntrinsicOrderEstimate
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Real pullback laws for the Levi-Civita connection

Differentiate the tensor transformation rule. The derivative of each
Jacobian contributes one Hessian. The change of the Levi-Civita
Christoffel symbols cancels precisely these terms.
-/

public section
noncomputable section
namespace KAWA.RealChart

open Set Filter Function
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {φ : E → E} {x : E}
local notation "Ten(" a ")" => (E [×a]→L[ℝ] ℝ)
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)
local notation "Lin" => (E →L[ℝ] E)

/-- Ordinary derivative of the pullback of a real tensor of rank m.
Every slot contributes a derivative of the Jacobian. -/
theorem fderiv_pullback {T S : E → Ten(m)}
    (hφ : ContDiffAt ℝ ∞ φ x) (hS : DifferentiableAt ℝ S (φ x))
    (he : ∀ᶠ y in 𝓝 x, ∀ w, T y w = S (φ y) (fderiv ℝ φ y ∘ w))
    (u : E) (w : Fin m → E) :
    fderiv ℝ T x u w = fderiv ℝ S (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x ∘ w) +
      ∑ i, S (φ x) (update (fderiv ℝ φ x ∘ w) i (fderiv ℝ (fderiv ℝ φ) x u (w i))) := by
  let A := fderiv ℝ φ
  have hd : DifferentiableAt ℝ A x := (hφ.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hh : T =ᶠ[𝓝 x] fun y ↦ ((S ∘ φ) y).compContinuousLinearMap (fun _ ↦ A y) := by
    filter_upwards [he] with y hy
    ext v
    exact hy v
  have hp := (hS.hasFDerivAt.comp x (hφ.differentiableAt (by simp)).hasFDerivAt)
    |>.continuousMultilinearMapCompContinuousLinearMap (F := fun _ ↦ E) (g := fun _ ↦ A)
      (fun _ ↦ hd.hasFDerivAt)
  rw [hh.fderiv_eq,hp.fderiv,add_apply,add_apply]
  congr 1
  rw [ContinuousLinearMap.comp_apply,ContinuousMultilinearMap.fderivCompContinuousLinearMap_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [A]
  · simp [h,A]

/-- Differentiating the pullback of the metric in three directions. -/
theorem fderiv_pullback_metric {g b : E → Bilin}
    (hφ : ContDiffAt ℝ ∞ φ x) (hg : DifferentiableAt ℝ g x)
    (hb : DifferentiableAt ℝ b (φ x))
    (he : ∀ᶠ y in 𝓝 x, ∀ v w, g y v w = b (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w))
    (u v w : E) :
    let A := fderiv ℝ φ x
    let H := fderiv ℝ (fderiv ℝ φ) x
    fderiv ℝ g x u v w = fderiv ℝ b (φ x) (A u) (A v) (A w) +
      b (φ x) (H u v) (A w) + b (φ x) (A v) (H u w) := by
  let A := fderiv ℝ φ
  have hd : DifferentiableAt ℝ A x := (hφ.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hl := (hg.hasFDerivAt.clm_apply (hasFDerivAt_const v x (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_const w x (𝕜 := ℝ))
  have hdv (v : E) := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x (𝕜 := ℝ))
  have hr := ((hb.hasFDerivAt.comp x (hφ.differentiableAt (by simp)).hasFDerivAt).clm_apply
    (hdv v)).clm_apply (hdv w)
  have h : (fun y ↦ g y v w) =ᶠ[𝓝 x] (fun y ↦ b (φ y) (A y v) (A y w)) :=
    he.mono fun _ hy ↦ hy v w
  have h' := congrArg (fun M : E →L[ℝ] ℝ ↦ M u) (hl.unique (hr.congr_of_eventuallyEq h))
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,zero_apply,map_zero,zero_add,comp_apply] at h'
  dsimp only
  rw [h']
  unfold A
  ring

/-- The second derivative of the coordinate change enters with a
positive sign on the target side of the Christoffel change law. -/
theorem christoffel_change [FiniteDimensional ℝ E] {g b : E → Bilin}
    (hφ : ContDiffAt ℝ ∞ φ x) (hs : Surjective (fderiv ℝ φ x))
    (hg : DifferentiableAt ℝ g x) (hb : DifferentiableAt ℝ b (φ x))
    (hp : ∀ v ≠ 0, 0 < g x v v) (hq : ∀ v ≠ 0, 0 < b (φ x) v v)
    (h : ∀ v w, b (φ x) v w = b (φ x) w v)
    (he : ∀ᶠ y in 𝓝 x, ∀ v w, g y v w = b (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w))
    (u v : E) :
    let A := fderiv ℝ φ x
    A (christoffel g x u v) =
      fderiv ℝ (fderiv ℝ φ) x u v + christoffel b (φ x) (A u) (A v) := by
  have hi : Injective (b (φ x)) := by
    obtain ⟨L,hL⟩ := positive_invertible hq
    rw [← hL]
    exact L.injective
  apply hi
  ext z
  obtain ⟨w,rfl⟩ := hs z
  rw [← he.self_of_nhds,christoffel_pairing hp,map_add,add_apply,christoffel_pairing hq]
  have hd := fderiv_pullback_metric hφ hg hb he
  have hH := hφ.isSymmSndFDerivAt (by simp)
  rw [hd u v w,hd v u w,hd w u v,hH.eq v u,hH.eq w u,hH.eq w v,
    h (fderiv ℝ (fderiv ℝ φ) x u w) (fderiv ℝ φ x v)]
  ring

/-- One covariant derivative is natural under a smooth coordinate
change with the associated Christoffel transformation law. -/
theorem covariantDeriv_change {T S : E → Ten(m)} {Γ Δ : E → E →L[ℝ] Lin}
    (hφ : ContDiffAt ℝ ∞ φ x) (hS : DifferentiableAt ℝ S (φ x))
    (he : ∀ᶠ y in 𝓝 x, ∀ w, T y w = S (φ y) (fderiv ℝ φ y ∘ w))
    (hΓ : ∀ u v, fderiv ℝ φ x (Γ x u v) = fderiv ℝ (fderiv ℝ φ) x u v +
      Δ (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x v)) (w : Fin (m+1) → E) :
    covariantDeriv Γ T x w = covariantDeriv Δ S (φ x) (fderiv ℝ φ x ∘ w) := by
  obtain ⟨u,v,rfl⟩ := Fin.exists_cons w
  rw [Fin.comp_cons,covariantDeriv_apply,covariantDeriv_apply,fderiv_pullback hφ hS he]
  simp_rw [he.self_of_nhds,comp_update,hΓ,ContinuousMultilinearMap.map_update_add,
    Finset.sum_add_distrib,comp_apply]
  ring

variable [FiniteDimensional ℝ E] {U V : Set E}

/-- The full real covariant jet is a tensor in every slot. The hypotheses
are local on the source open set U and the target open set V. -/
theorem covariantJet_change {g b : E → Bilin} {T S : E → Ten(m)}
    (ho : IsOpen U) (ho' : IsOpen V) (ht : MapsTo φ U V)
    (hφ : ContDiffOn ℝ ∞ φ U) (hs : ∀ x ∈ U, Surjective (fderiv ℝ φ x))
    (hg : ContDiffOn ℝ ∞ g U) (hb : ContDiffOn ℝ ∞ b V)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < g x v v) (hq : ∀ y ∈ V, ∀ v ≠ 0, 0 < b y v v)
    (h : ∀ y ∈ V, ∀ v w, b y v w = b y w v)
    (he : ∀ x ∈ U, ∀ v w, g x v w = b (φ x) (fderiv ℝ φ x v) (fderiv ℝ φ x w))
    (hS : ContDiffOn ℝ ∞ S V) (hT : ∀ x ∈ U, ∀ w, T x w = S (φ x) (fderiv ℝ φ x ∘ w))
    (j : ℕ) : ∀ x ∈ U, ∀ w, covariantJet (christoffel g) T j x w =
      covariantJet (christoffel b) S j (φ x) (fderiv ℝ φ x ∘ w) := by
  induction j with
  | zero => exact hT
  | succ j ih =>
    intro z hz w
    have hU := ho.mem_nhds hz
    have hV := ho'.mem_nhds (ht hz)
    have hΓ := christoffel_change (hφ.contDiffAt hU) (hs z hz)
      ((hg.contDiffAt hU).differentiableAt (by simp))
      ((hb.contDiffAt hV).differentiableAt (by simp))
      (hp z hz) (hq _ (ht hz)) (h _ (ht hz)) (Filter.eventually_of_mem hU he)
    have hD := contDiffOn_covariantJet ho' (contDiffOn_christoffel ho' hb hq) hS j
    exact covariantDeriv_change (hφ.contDiffAt hU) ((hD.contDiffAt hV).differentiableAt (by simp))
      (Filter.eventually_of_mem hU ih) hΓ w

/-- The pointwise metric tensor norm is unchanged by an isometry
between the two real coordinate pairings. -/
theorem metricNorm_change {a b : Bilin} {T S : Ten(m)} {L : Lin}
    (hs : Surjective L)
    (h : ∀ v w, a v w = a w v)
    (hp : ∀ v ≠ 0, 0 < a v v) (hq : ∀ v ≠ 0, 0 < b v v)
    (he : ∀ v w, a v w = b (L v) (L w)) (hT : ∀ w, T w = S (L ∘ w)) :
    metricNorm a T = metricNorm b S := by
  obtain ⟨e,he'⟩ := exists_metric_frame h hp
  have hi : Injective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) rfl).mpr hs
  let f := e.map (LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩)
  have hf (i j : Fin (Module.finrank ℝ E)) : b (f i) (f j) = if i = j then 1 else 0 := by
    exact (he _ _).symm.trans (he' i j)
  rw [metricNorm_eq hp e he',metricNorm_eq hq f hf,frameNorm,frameNorm]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ congrArg (fun z : ℝ ↦ z^2)
    (hT (e ∘ i)))

end KAWA.RealChart
