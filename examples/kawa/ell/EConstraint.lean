module

public import EAutonomous
public import ECoercivity
public import ESquareEnergy

/-! # Elliptic regularity via a squared constraint -/

public section
noncomputable section
namespace KAWA.Elliptic
open Set Filter MeasureTheory DifferentialGeometry.Analysis.Schauder
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 5

variable {n l : ℕ} {α ε lam : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "W" => EuclideanSpace ℝ (Fin l)
local notation "P" => (E →L[ℝ] W)
variable {U : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
  {Ψ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin l)) → ℝ}

/-- A scalar constraint on a first derivative gains all orders of regularity
when the symmetric correction has constant weak divergence and restores
positive definiteness at the center. -/
theorem smooth_of_constraint (hn : 1 ≤ n) (ha : 0 < α) (hb : α < 1) (ho : IsOpen U)
    (hu : isLocallyHolderCkAlpha 1 α u U) {x : E} (hx : x ∈ U) (hz : fderiv ℝ u x = 0)
    {F : P → ℝ} (hF : ContDiff ℝ ∞ F) (he : ∀ y ∈ U, F (fderiv ℝ u y) = 0)
    (B : P →L[ℝ] P →L[ℝ] ℝ) (hb' : ∀ A C, B A C = B C A)
    (hp : ∀ A : P, A ≠ 0 → 0 < (fderiv ℝ F 0 A)^2 + B A A)
    (g : W)
    (hw : ∀ ζ : E → W, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U →
      (∫ y in U, B (fderiv ℝ u y) (fderiv ℝ ζ y)) = -(∫ y in U, ⟪ζ y,g⟫_ℝ)) :
    ∃ V ∈ 𝓝 x, IsOpen V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ u V := by
  have h0 := he x hx
  rw [hz] at h0
  obtain ⟨Ψ,hΨ,hgrad,hess⟩ := square_energy hF h0 B hb'
  obtain ⟨lam,ε,hl,hε,hco⟩ := hessian_coercive_near_zero hΨ
    (fun A hA ↦ (hp A hA).trans_eq (hess A).symm)
  have hs := (hu.1.continuousOn_fderiv_of_isOpen ho (by simp)).continuousAt (ho.mem_nhds hx)
  have ht : ∀ᶠ y in 𝓝 x, ‖fderiv ℝ u y‖ < ε :=
    hs.norm.eventually (gt_mem_nhds (by simpa only [hz,norm_zero] using hε))
  obtain ⟨V,hV,hvo,hxv⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx) ht)
  have hv : V ⊆ U := fun _ h ↦ (hV h).1
  have hu' : isLocallyHolderCkAlpha 1 α u V :=
    ⟨hu.1.mono hv,fun K hk hkv ↦ hu.2 K hk (hkv.trans hv)⟩
  refine ⟨V,hvo.mem_nhds hxv,hvo,hv,smooth_autonomous hn ha hb hvo hΨ hl hco hu'
    (fun y hy ↦ le_of_lt (show ‖fderiv ℝ u y‖ < ε from (hV hy).2)) g ?_⟩
  intro ζ hd hc hk
  have eq : ∀ y ∈ V, fderiv ℝ Ψ (fderiv ℝ u y) (fderiv ℝ ζ y) =
      B (fderiv ℝ u y) (fderiv ℝ ζ y) := by
    intro y hy
    rw [hgrad _ (he _ (hv hy))]
  have restrict (T : E → ℝ) (ht : ∀ y ∉ tsupport ζ, T y = 0) :
      (∫ y in V, T y) = ∫ y in U, T y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (show ∀ y ∉ V, T y = 0 from fun y hy ↦ ht _ (mt (@hk y) hy)),
      setIntegral_eq_integral_of_forall_compl_eq_zero
      (show ∀ y ∉ U, T y = 0 from fun y hy ↦ ht _ (fun hyk ↦ hy (hv (hk hyk))))]
  refine (setIntegral_congr_fun hvo.measurableSet eq).trans ?_
  rw [restrict (fun y ↦ B (fderiv ℝ u y) (fderiv ℝ ζ y))
        (fun y hy ↦ by simp only [fderiv_of_notMem_tsupport ℝ hy,map_zero]),
      restrict (fun y ↦ ⟪ζ y,g⟫_ℝ)
        (fun y hy ↦ by simp only [image_eq_zero_of_notMem_tsupport hy,inner_zero_left]),
      hw ζ hd hc (hk.trans hv)]

end KAWA.Elliptic
