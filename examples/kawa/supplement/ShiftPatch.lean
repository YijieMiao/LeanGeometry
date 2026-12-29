module

public import DefectTransfer
import all CutoffError

/-!
# Patching a localized source into the global forcing graph

A fixed spatial cutoff turns any classically measured scalar Hölder
function on the closed cylinder into a global forcing term. The same
continuous linear map handles every parameter and every local datum.
-/

public section
namespace KAWA.LocalShift
open Set Filter LeanGeometry KAWA.Cutoff
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal ENNReal Topology Manifold ContDiff
set_option maxHeartbeats 1300000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024

variable {α : ℝ≥0}

private theorem graph_bound {E : Type*} [MetricSpace E]
    (g : ↥(holderGraph (Prod.fst : E × E → E) Prod.snd
      (fun q ↦ dist q.1 q.2 ^ (α : ℝ)))) :
    (∀ p, ‖g.val.1 p‖ ≤ ‖g‖) ∧ HolderWith ‖g‖₊ α (fun p ↦ g.val.1 p) := by
  have h := (holderGraph.norm_le_iff g (norm_nonneg _)).mp le_rfl
  refine ⟨h.1, ?_⟩
  intro p q
  by_cases he : p = q
  · subst q
    simp
  have hd := Real.rpow_pos_of_pos (dist_pos.mpr he) (α : ℝ)
  have hv : ‖(g.val.1 p - g.val.1 q) / dist p q ^ (α : ℝ)‖ ≤ ‖g‖ := h.2 (p,q)
  rw [norm_div, Real.norm_of_nonneg hd.le] at hv
  have hb := (div_le_iff₀ hd).mp hv
  rw [edist_dist, edist_dist, dist_eq_norm]
  have hh : ENNReal.ofReal ‖g.val.1 p - g.val.1 q‖ ≤
      ENNReal.ofReal ((‖g‖₊ : ℝ) * dist p q ^ (α : ℝ)) := ENNReal.ofReal_le_ofReal hb
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg] at hh
  exact hh


variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "J" => (Icc (0 : ℝ) 1)
variable (x : EuclideanSpace ℝ ι) (r : ℝ≥0)
local notation "Q" => cylinder x r 1
local notation "G" => (holderGraph (Prod.fst : Q × Q → Q) Prod.snd
  (fun q ↦ dist (Prod.fst q) (Prod.snd q) ^ (α : ℝ)))

private theorem cutoff_control {η : EU → ℝ} (hη : ContDiff ℝ 1 η) (hl : α ≤ 1) :
    ∃ B : ℝ≥0, ∀ g : ↥G, ∃ f : ParabolicPoint EU → ℝ,
      Controlled α (B * ‖g‖₊) (cylinder x r 1) f ∧
      ∀ p, ∀ hp : p ∈ cylinder x r 1, f p = η p.space * g.val.1 ⟨p,hp⟩ := by
  classical
  let m := fun y ↦ η y • ContinuousLinearMap.id ℝ ℝ
  have hmc : ContDiff ℝ 1 m := hη.smul contDiff_const
  obtain ⟨M,hM⟩ := of_spatial (x := x) (R := r) (T := 1) hl hmc
  refine ⟨2*M,?_⟩
  intro g
  let h := fun p ↦ if hp : p ∈ cylinder x r 1 then g.val.1 ⟨p,hp⟩ else 0
  have hv (p) (hp : p ∈ cylinder x r 1) : h p = g.val.1 ⟨p,hp⟩ := by simp only [h,hp,dite_true]
  have hg := graph_bound g
  have hcontrol : Controlled α ‖g‖₊ (cylinder x r 1) h := by
    refine ⟨fun p hp ↦ ?_,?_⟩
    · rw [hv p hp]
      exact hg.1 _
    · have he : (cylinder x r 1).domRestrict h = (fun p : ↥Q ↦ g.val.1 p) :=
        funext fun p ↦ hv _ p.property
      rw [he]
      exact hg.2
  refine ⟨_, hM.apply hcontrol, fun p hp ↦ ?_⟩
  exact congrArg (η p.space * ·) (hv p hp)


variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {s : Finset X} {e : X → Chart n X} {K : X → Set (Fin n → ℂ)}
local notation "F" => (chartForcing s e K (α : ℝ))


/-- Multiplication by a fixed cutoff followed by extension through
one chart is a bounded linear map into the global forcing space. Its
values are zero off the image of the support of the cutoff. -/
theorem exists_patch_forcing (L : EU ≃L[ℝ] V)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (ha : 0 < α) (hl : α ≤ 1) (i : ↥s)
    (hm : MapsTo L (Metric.closedBall x (r : ℝ)) (K i))
    {η : EU → ℝ} (hη : ContDiff ℝ 1 η) (hs : tsupport η ⊆ Metric.ball x (r : ℝ)) :
    ∃ T : ↥G →L[ℝ] ↥F, ∀ g : ↥G,
      (∀ z, ∀ hz : z ∈ Metric.closedBall x (r : ℝ), ∀ t : ↥J,
        (T g).val.1 ((e i).val.symm (L z),t) =
          η z * g.val.1 ⟨parabolicPoint t.val z,t.property,hz⟩) ∧
      ∀ y ∉ ((e i).val.symm ∘ L) '' tsupport η, ∀ t : ↥J, (T g).val.1 (y,t) = 0 := by

  classical
  let a := e i
  have hmap : MapsTo L (Metric.closedBall x (r : ℝ)) a.val.target :=
    fun _ hy ↦ (hK i).2 (hm hy)
  have hr := hs.trans Metric.ball_subset_closedBall
  have hh : MapsTo L (tsupport η) a.val.target := fun _ hy ↦ hmap (hr hy)
  let S := (a.val.symm ∘ L) '' tsupport η
  have hS : IsCompact S :=
    ((isCompact_closedBall x (r : ℝ)).of_isClosed_subset (isClosed_tsupport η) hr).image_of_continuousOn
      (a.val.continuousOn_symm.comp L.continuous.continuousOn hh)
  have hi (y) (hy : y ∈ S) :
      y ∈ a.val.source ∧ L.symm (a.val y) ∈ Metric.ball x (r : ℝ) := by
    obtain ⟨z, hz, rfl⟩ := hy
    refine ⟨a.val.map_target (hh hz), ?_⟩
    rw [Function.comp_apply,a.val.right_inv (hh hz),L.symm_apply_apply]
    exact hs hz
  obtain ⟨B,hB⟩ := cutoff_control x r hη hl
  obtain ⟨C,_,H⟩ := exists_chartForcing_of_local_defect L x r s hK ha hl a hmap hS hi
  have hf (g : ↥G) : ∃ b : ↥F, ‖b‖ ≤ C * B * ‖g‖ ∧
      (∀ z, ∀ hz : z ∈ Metric.closedBall x (r : ℝ), ∀ t : ↥J,
        b.val.1 (a.val.symm (L z),t) = η z * g.val.1 ⟨parabolicPoint t.val z,t.property,hz⟩) ∧
      ∀ y ∉ S, ∀ t : ↥J, b.val.1 (y,t) = 0 := by
    obtain ⟨f,hf,hv⟩ := hB g
    have hz (p) (hp : p ∈ cylinder x r 1) (hy : a.val.symm (L p.space) ∉ S) : f p = 0 := by
      have hs' : p.space ∉ tsupport η := fun h ↦ hy ⟨p.space,h,rfl⟩
      rw [hv p hp,image_eq_zero_of_notMem_tsupport hs',zero_mul]
    obtain ⟨b,hb,hb₀,hb₁⟩ := H 1 (B * ‖g‖₊) f hf hz
    refine ⟨b,?_,?_,hb₀⟩
    · rwa [mul_assoc,← coe_nnNorm g,← NNReal.coe_mul]
    · intro z hz t
      have hp : t.val ∈ Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) := t.property
      have h := hb₁ z hz t
      rw [projIcc_of_mem _ hp] at h
      exact h.trans (hv (parabolicPoint t.val z) ⟨hp,hz⟩)
  choose b hb hv hzero using hf
  let T : ↥G →ₗ[ℝ] ↥F :=
    { toFun := b
      map_add' := by
        intro u v
        apply holderGraph.ext
        rintro ⟨y,t⟩
        change (b (u+v)).val.1 (y,t) = (b u).val.1 (y,t) + (b v).val.1 (y,t)
        by_cases hy : y ∈ S
        · obtain ⟨z,hz,rfl⟩ := hy
          refine (hv _ z (hr hz) t).trans (?_ : _ = _)
          exact (mul_add _ _ _).trans (congrArg₂ (· + ·) (hv u z (hr hz) t).symm
            (hv v z (hr hz) t).symm)
        · exact (hzero _ y hy t).trans ((zero_add _).symm.trans
            (congrArg₂ (· + ·) (hzero u y hy t).symm (hzero v y hy t).symm))
      map_smul' := by
        intro c u
        apply holderGraph.ext
        rintro ⟨y,t⟩
        change (b (c • u)).val.1 (y,t) = c * (b u).val.1 (y,t)
        by_cases hy : y ∈ S
        · obtain ⟨z,hz,rfl⟩ := hy
          refine (hv _ z (hr hz) t).trans (?_ : _ = _)
          exact (mul_left_comm _ c _).trans (congrArg (c * ·) (hv u z (hr hz) t).symm)
        · exact (hzero _ y hy t).trans ((mul_zero c).symm.trans
            (congrArg (c * ·) (hzero u y hy t).symm)) }
  exact ⟨T.mkContinuous (C * B) hb,fun g ↦ ⟨hv g,hzero g⟩⟩

end KAWA.LocalShift
