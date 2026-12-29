module

public import SmoothDescent
import all SmoothDescent
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth parameter families in the supremum and quotient norms

Pointwise derivatives determine the Fréchet derivative into ℓ∞ if the
derivative family is continuous in the sup norm. Induction applies this
test to the values and then independently to all divided differences.
-/

public section
namespace LeanGeometry.holderGraph
open Set Filter
open scoped ContDiff Topology ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type*} {U : Set E}
local notation "B(" I "," F ")" => (lp (fun _ : I => F) ∞)

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem flip_exists :
    ∃ A : B(I,(E →L[ℝ] F)) →L[ℝ] E →L[ℝ] B(I,F),
      ∀ g v i, (A g v).val i = g.val i v := by
  let W : Type _ := B(I,(E →L[ℝ] F))
  have h (g : W) (v : E) (i : I) : ‖g.val i v‖ ≤ ‖g‖ * ‖v‖ :=
    ((g.val i).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (lp.norm_apply_le_norm ENNReal.top_ne_zero g i) (norm_nonneg _))
  let L : W →ₗ[ℝ] E →ₗ[ℝ] B(I,F) :=
    { toFun := fun g =>
        { toFun := fun v => ⟨fun i => g.val i v,
            memℓp_infty ⟨_,forall_mem_range.mpr (h g v)⟩⟩
          map_add' := fun x y => lp.ext (funext fun i => map_add (g.val i) x y)
          map_smul' := fun c v => lp.ext (funext fun i => map_smul (g.val i) c v) }
      map_add' := fun _ _ => LinearMap.ext fun _ => lp.ext (funext fun _ => rfl)
      map_smul' := fun _ _ => LinearMap.ext fun _ => lp.ext (funext fun _ => rfl) }
  have hb (g : W) (v : E) : ‖L g v‖ ≤ 1 * ‖g‖ * ‖v‖ := by
    rw [one_mul]
    exact lp.norm_le_of_forall_le (by positivity) (h g v)
  exact ⟨L.mkContinuous₂ 1 hb,fun _ _ _ => rfl⟩

private theorem uniform_deriv {f : I → E → F} {g : E → B(I,F)}
    {D : E → B(I,(E →L[ℝ] F))} {x : E}
    (hx : U ∈ 𝓝 x) (he : ∀ y ∈ U, ∀ i, (g y).val i = f i y)
    (hd : ∀ y ∈ U, ∀ i, HasFDerivAt (f i) ((D y).val i) y) (hc : ContinuousAt D x)
    (L : E →L[ℝ] B(I,F)) (hL : ∀ v i, (L v).val i = (D x).val i v) :
    HasFDerivAt g L x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hx (hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)))
  have hx' := Metric.mem_ball_self (x := x) hr
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  apply lp.norm_le_of_forall_le (by positivity)
  intro i
  change ‖(g y).val i - (g x).val i - (L (y - x)).val i‖ ≤ ε * ‖y-x‖
  rw [he _ (h hy).1,he _ (h hx').1,hL]
  apply (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (hd z (h hz).1 i).hasFDerivWithinAt) _ hx' hy
  intro z hz
  have hb : dist (D z) (D x) < ε := (h hz).2
  rw [dist_eq_norm] at hb
  exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (D z - D x) i).trans hb.le

private theorem uniform_smooth (k : ℕ) (ho : IsOpen U) (f : I → E → F) (g : E → B(I,F))
    (he : ∀ y ∈ U, ∀ i, (g y).val i = f i y)
    (hs : ∀ y ∈ U, ∀ i, ContDiffAt ℝ ∞ (f i) y)
    (hb : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ U, ∀ i, ‖iteratedFDeriv ℝ j (f i) y‖ ≤ C) :
    ∀ x ∈ U, ContDiffAt ℝ k g x := by
  induction k generalizing F with
  | zero =>
    intro x hx
    obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
    obtain ⟨C,hC,hd⟩ := hb 1
    have hl : LipschitzOnWith ⟨C,hC⟩ g (Metric.ball x r) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro y hy z hz
      rw [dist_eq_norm, dist_eq_norm]
      apply lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg _))
      intro i
      change ‖(g y).val i - (g z).val i‖ ≤ C * ‖y-z‖
      rw [he _ (h hy),he _ (h hz)]
      exact (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
        (fun a ha => (hs a (h ha) i).differentiableAt (by simp))
        (fun a ha => by simpa only [norm_iteratedFDeriv_one] using hd a (h ha) i) hz hy
    exact contDiffAt_zero.mpr ⟨_,Metric.ball_mem_nhds _ hr,hl.continuousOn⟩
  | succ k ih =>
    have hj (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ U, ∀ i,
        ‖iteratedFDeriv ℝ j (fderiv ℝ (f i)) y‖ ≤ C := by
      simp only [norm_iteratedFDeriv_fderiv]
      exact hb (j+1)
    have hD (y : E) : ∃ D : B(I,(E →L[ℝ] F)), y ∈ U → ∀ i, D.val i = fderiv ℝ (f i) y := by
      by_cases hy : y ∈ U
      · obtain ⟨C,_,h⟩ := hj 0
        simp only [norm_iteratedFDeriv_zero] at h
        exact ⟨⟨fun i => fderiv ℝ (f i) y,
          memℓp_infty ⟨C,forall_mem_range.mpr (h y hy)⟩⟩,fun _ _ => rfl⟩
      exact ⟨0,fun h => (hy h).elim⟩
    choose D hD using hD
    have hc := ih (fun i => fderiv ℝ (f i)) D hD
      (fun y hy i => (hs y hy i).fderiv_right (by simp)) hj
    obtain ⟨A,hA⟩ := flip_exists (E := E) (F := F) (I := I)
    intro x hx
    refine contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨A ∘ D,⟨U,ho.mem_nhds hx,?_⟩, A.contDiff.contDiffAt.comp x (hc x hx)⟩
    intro y hy
    refine uniform_deriv (ho.mem_nhds hy) he ?_ (hc y hy).continuousAt _ (hA _)
    intro z hz i
    rw [hD z hz]
    exact ((hs z hz i).differentiableAt (by simp)).hasFDerivAt

end

variable {P Q : Type*}

/-- Smoothness into the full graph norm follows from uniform bounds on all
parameter derivatives of the values and of the normalized increments. -/
theorem exists_smooth_of_uniform_bounds (a b : Q → P) (d : Q → ℝ)
    (ho : IsOpen U) (f : E → P → ℝ)
    (hs : ∀ y ∈ U, ∀ i, ContDiffAt ℝ ∞ (fun z => f z i) y)
    (hb : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ U,
      (∀ i, ‖iteratedFDeriv ℝ j (fun z => f z i) y‖ ≤ C) ∧
      (∀ q, ‖iteratedFDeriv ℝ j
        (fun z => (f z (a q) - f z (b q)) / d q) y‖ ≤ C)) :
    ∃ g : E → ↥(holderGraph a b d), ∀ x ∈ U, ContDiffAt ℝ ∞ g x ∧ ∀ i, (g x).val.1 i = f x i := by
  have hg (x : E) : ∃ g : ↥(holderGraph a b d), x ∈ U → ∀ i, g.val.1 i = f x i := by
    by_cases hx : x ∈ U
    · obtain ⟨C,_,h⟩ := hb 0
      simp only [norm_iteratedFDeriv_zero] at h
      exact (exists_of_bound (f x) (h x hx).1 (h x hx).2).elim fun g hg => ⟨g,fun _ => hg⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose g hg using hg
  refine ⟨g,fun x hx => ⟨?_,hg x hx⟩⟩
  let A : ↥(holderGraph a b d) →ₗᵢ[ℝ] _ := (holderGraph a b d).subtypeₗᵢ
  apply smooth_of_isometric_comp A
  rw [contDiffAt_infty]
  intro k
  have h₁ := uniform_smooth k ho (fun i z => f z i) (fun y => (g y).val.1)
    hg hs (fun j => (hb j).elim fun C h => ⟨C,h.1,fun y hy => (h.2 y hy).1⟩) x hx
  have h₂ := uniform_smooth k ho
    (fun q z => (f z (a q) - f z (b q)) / d q) (fun y => (g y).val.2)
    (fun y hy q => by rw [(g y).property q,hg y hy,hg y hy])
    (fun y hy q => ((hs y hy _).sub (hs y hy _)).div_const _)
    (fun j => (hb j).elim fun C h => ⟨C,h.1,fun y hy => (h.2 y hy).2⟩) x hx
  exact h₁.prodMk h₂

end LeanGeometry.holderGraph
