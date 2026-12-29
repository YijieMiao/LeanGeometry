module

public import LeanGeometry.Geometry.Kahler.FirstChern
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Local holomorphic coordinates of a biholomorphism

All statements hold on actual overlaps of atlas charts. No chosen chart
is assumed to have the entire model space as its target.
-/

public section
noncomputable section
namespace KAWA
open Set Filter Matrix IsManifold
open scoped ContDiff Topology Manifold
local notation "V(" m ")" => (Fin m → ℂ)
local notation "J(" m ")" => 𝓘(ℂ,V(m))
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {n : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace V(n) M] [IsManifold J(n) ω M]
  [TopologicalSpace N] [ChartedSpace V(n) N] [IsManifold J(n) ω N]
  (g : Diffeomorph J(n) J(n) M N ω)

theorem biholo_coordinate_smooth (e : Chart n M) (f : Chart n N) {z : V(n)}
    (hz : z ∈ e.val.target) (hx : g (e.val.symm z) ∈ f.val.source) :
    ContDiffAt ℂ ω (f.val ∘ g ∘ e.val.symm) z := by
  have he := subset_maximalAtlas (I := J(n)) (n := ω) e.property
  have hf := subset_maximalAtlas (I := J(n)) (n := ω) f.property
  exact contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas hf hx).comp z
    ((g.contMDiff _).comp z (contMDiffAt_symm_of_mem_maximalAtlas he hz)))

omit [IsManifold J(n) ω M] [IsManifold J(n) ω N] in
theorem biholo_coordinate_near (e : Chart n M) (f : Chart n N) {z : V(n)}
    (hz : z ∈ e.val.target) (hx : g (e.val.symm z) ∈ f.val.source) :
    ∀ᶠ y in 𝓝 z, y ∈ e.val.target ∧ g (e.val.symm y) ∈ f.val.source :=
  (e.val.open_target.eventually_mem hz).and
    ((g.continuous.continuousAt.comp (e.val.continuousAt_symm hz)).tendsto.eventually
      (f.val.open_source.eventually_mem hx))

theorem biholo_coordinate_left (e : Chart n M) (f : Chart n N) {z : V(n)}
    (hz : z ∈ e.val.target) (hx : g (e.val.symm z) ∈ f.val.source) (u : V(n)) :
    fderiv ℂ (e.val ∘ g.symm ∘ f.val.symm) (f.val (g (e.val.symm z)))
      (fderiv ℂ (f.val ∘ g ∘ e.val.symm) z u) = u := by
  have ht : g.symm (f.val.symm (f.val (g (e.val.symm z)))) ∈ e.val.source := by
    rw [f.val.left_inv hx,g.symm_apply_apply]
    exact e.val.map_target hz
  have hd := (biholo_coordinate_smooth g e f hz hx).differentiableAt (by simp)
  have hi := (biholo_coordinate_smooth g.symm f e (f.val.map_source hx) ht).differentiableAt
    (by simp)
  have he : (e.val ∘ g.symm ∘ f.val.symm) ∘ (f.val ∘ g ∘ e.val.symm) =ᶠ[𝓝 z] id := by
    filter_upwards [biholo_coordinate_near g e f hz hx] with y hy
    simp only [Function.comp_apply,f.val.left_inv hy.2,g.symm_apply_apply,e.val.right_inv hy.1,
      id_eq]
  have hc := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z hi hd,fderiv_id] at hc
  exact DFunLike.congr_fun hc u

theorem biholo_coordinate_injective (e : Chart n M) (f : Chart n N) {z : V(n)}
    (hz : z ∈ e.val.target) (hx : g (e.val.symm z) ∈ f.val.source) :
    Function.Injective (fderiv ℂ (f.val ∘ g ∘ e.val.symm) z) :=
  Function.LeftInverse.injective (biholo_coordinate_left g e f hz hx)

theorem biholo_target_change (e : Chart n M) (f k : Chart n N) {z : V(n)}
    (hz : z ∈ e.val.target) (hx : g (e.val.symm z) ∈ f.val.source)
    (hk : g (e.val.symm z) ∈ k.val.source) (v : V(n)) :
    fderiv ℂ (k.val ∘ f.val.symm) (f.val (g (e.val.symm z)))
      (fderiv ℂ (f.val ∘ g ∘ e.val.symm) z v) =
      fderiv ℂ (k.val ∘ g ∘ e.val.symm) z v := by
  have ht : f.val.symm (f.val (g (e.val.symm z))) ∈ k.val.source := by
    rwa [f.val.left_inv hx]
  have he : (k.val ∘ f.val.symm) ∘ (f.val ∘ g ∘ e.val.symm) =ᶠ[𝓝 z]
      k.val ∘ g ∘ e.val.symm := by
    filter_upwards [biholo_coordinate_near g e f hz hx] with y hy
    simp only [Function.comp_apply,f.val.left_inv hy.2]
  have hc := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z ((chart_change_contDiffAt f k (f.val.map_source hx) ht).differentiableAt
    (by simp)) ((biholo_coordinate_smooth g e f hz hx).differentiableAt (by simp))] at hc
  exact DFunLike.congr_fun hc v

theorem biholo_source_change (e k : Chart n M) (f : Chart n N) {z : V(n)}
    (hz : z ∈ e.val.target) (hk : e.val.symm z ∈ k.val.source)
    (hx : g (e.val.symm z) ∈ f.val.source) (v : V(n)) :
    fderiv ℂ (f.val ∘ g ∘ k.val.symm) (k.val (e.val.symm z))
      (fderiv ℂ (k.val ∘ e.val.symm) z v) =
      fderiv ℂ (f.val ∘ g ∘ e.val.symm) z v := by
  have ht : g (k.val.symm (k.val (e.val.symm z))) ∈ f.val.source := by
    rwa [k.val.left_inv hk]
  have he : (f.val ∘ g ∘ k.val.symm) ∘ (k.val ∘ e.val.symm) =ᶠ[𝓝 z]
      f.val ∘ g ∘ e.val.symm := by
    filter_upwards [(e.val.continuousAt_symm hz).tendsto.eventually
      (k.val.open_source.eventually_mem hk)] with y hy
    simp only [Function.comp_apply,k.val.left_inv hy]
  have hc := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z ((biholo_coordinate_smooth g k f (k.val.map_source hk) ht).differentiableAt
    (by simp)) ((chart_change_contDiffAt e k hz hk).differentiableAt (by simp))] at hc
  exact DFunLike.congr_fun hc v

end KAWA
