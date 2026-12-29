module

public import LeanGeometry.Geometry.Kahler.FirstChern
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Tactic.FinCases

/-! # Pullback of closed real (1,1) forms under a holomorphic map

The chart argument of BiholoCharts and BiholoPullback applies to rectangular
complex differentials, including at critical points of the map. We use it
for the pullback term of (4.6) in KAWA §4.5.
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

variable {n m : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace V(n) M] [IsManifold J(n) ω M]
  [TopologicalSpace N] [ChartedSpace V(m) N] [IsManifold J(m) ω N]
  (g : C^ω⟮J(n), M; J(m), N⟯)

private theorem holomorphic_coordinate_smooth (e : Chart n M) (f : Chart m N) {z : V(n)}
    (hz : z ∈ e.val.target) (hx : g (e.val.symm z) ∈ f.val.source) :
    ContDiffAt ℂ ω (f.val ∘ g ∘ e.val.symm) z := by
  have he := subset_maximalAtlas (I := J(n)) (n := ω) e.property
  have hf := subset_maximalAtlas (I := J(m)) (n := ω) f.property
  exact contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas hf hx).comp z
    ((g.contMDiff _).comp z (contMDiffAt_symm_of_mem_maximalAtlas he hz)))

omit [IsManifold J(n) ω M] [IsManifold J(m) ω N] in
private theorem holomorphic_coordinate_near (e : Chart n M) (f : Chart m N) {z : V(n)}
    (hz : z ∈ e.val.target) (hx : g (e.val.symm z) ∈ f.val.source) :
    ∀ᶠ y in 𝓝 z, y ∈ e.val.target ∧ g (e.val.symm y) ∈ f.val.source :=
  (e.val.open_target.eventually_mem hz).and
    ((g.contMDiff.continuous.continuousAt.comp (e.val.continuousAt_symm hz)).tendsto.eventually
      (f.val.open_source.eventually_mem hx))

private theorem holomorphic_target_change (e : Chart n M) (f k : Chart m N) {z : V(n)}
    (hz : z ∈ e.val.target) (hx : g (e.val.symm z) ∈ f.val.source)
    (hk : g (e.val.symm z) ∈ k.val.source) (v : V(n)) :
    fderiv ℂ (k.val ∘ f.val.symm) (f.val (g (e.val.symm z)))
      (fderiv ℂ (f.val ∘ g ∘ e.val.symm) z v) =
      fderiv ℂ (k.val ∘ g ∘ e.val.symm) z v := by
  have ht : f.val.symm (f.val (g (e.val.symm z))) ∈ k.val.source := by
    rwa [f.val.left_inv hx]
  have he : (k.val ∘ f.val.symm) ∘ (f.val ∘ g ∘ e.val.symm) =ᶠ[𝓝 z]
      k.val ∘ g ∘ e.val.symm := by
    filter_upwards [holomorphic_coordinate_near g e f hz hx] with y hy
    simp only [Function.comp_apply,f.val.left_inv hy.2]
  have hc := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z ((chart_change_contDiffAt f k (f.val.map_source hx) ht).differentiableAt
    (by simp)) ((holomorphic_coordinate_smooth g e f hz hx).differentiableAt (by simp))] at hc
  exact DFunLike.congr_fun hc v

private theorem holomorphic_source_change (e k : Chart n M) (f : Chart m N) {z : V(n)}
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
  rw [fderiv_comp z ((holomorphic_coordinate_smooth g k f (k.val.map_source hk) ht).differentiableAt
    (by simp)) ((chart_change_contDiffAt e k hz hk).differentiableAt (by simp))] at hc
  exact DFunLike.congr_fun hc v

private def holomorphicRaw (b : ↥(closedForms m N)) : RawForm n M := by
  classical
  exact fun e z ↦ if z ∈ e.val.target then
    let f := achart V(m) (g (e.val.symm z))
    let F := f.val ∘ g ∘ e.val.symm
    (b.val f (F z)).compContinuousLinearMap (fderiv ℝ F z)
    else 0

private theorem holomorphicRaw_eval (b : ↥(closedForms m N)) (e : Chart n M) (f : Chart m N)
    {z : V(n)} (hz : z ∈ e.val.target) (hx : g (e.val.symm z) ∈ f.val.source) (u v : V(n)) :
    holomorphicRaw g b e z ![u,v] = b.val f (f.val (g (e.val.symm z)))
      ![fderiv ℂ (f.val ∘ g ∘ e.val.symm) z u,fderiv ℂ (f.val ∘ g ∘ e.val.symm) z v] := by
  let k : Chart m N := achart V(m) (g (e.val.symm z))
  have hk : g (e.val.symm z) ∈ k.val.source := mem_chart_source _ _
  have hf : k.val.symm (k.val (g (e.val.symm z))) ∈ f.val.source := by rwa [k.val.left_inv hk]
  have hd := (holomorphic_coordinate_smooth g e k hz hk).differentiableAt (by simp)
  dsimp only [k] at hd
  have he : holomorphicRaw g b e z ![u,v] = b.val k (k.val (g (e.val.symm z)))
      ![fderiv ℂ (k.val ∘ g ∘ e.val.symm) z u,fderiv ℂ (k.val ∘ g ∘ e.val.symm) z v] := by
    simp only [holomorphicRaw,ite_eq_left hz,ContinuousAlternatingMap.compContinuousLinearMap_apply,
      hd.fderiv_restrictScalars ℝ]
    congr 1
    ext i : 1
    fin_cases i <;> rfl
  rw [he,b.property.2.2 k f _ (k.val.map_source hk) hf,k.val.left_inv hk,
    holomorphic_target_change g e k f hz hk hx,holomorphic_target_change g e k f hz hk hx]

private theorem holomorphicRaw_near (b : ↥(closedForms m N)) (e : Chart n M) (f : Chart m N)
    {z : V(n)} (hz : z ∈ e.val.target) (hx : g (e.val.symm z) ∈ f.val.source) :
    holomorphicRaw g b e =ᶠ[𝓝 z] fun y ↦ (b.val f ((f.val ∘ g ∘ e.val.symm) y)).compContinuousLinearMap
      (fderiv ℝ (f.val ∘ g ∘ e.val.symm) y) := by
  filter_upwards [holomorphic_coordinate_near g e f hz hx] with y hy
  have hd := (holomorphic_coordinate_smooth g e f hy.1 hy.2).differentiableAt (by simp)
  ext v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv,holomorphicRaw_eval g b e f hy.1 hy.2,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    hd.fderiv_restrictScalars ℝ]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem holomorphicRaw_mem (b : ↥(closedForms m N)) : holomorphicRaw g b ∈ closedForms n M := by
  refine ⟨fun e z hz ↦ by simp only [holomorphicRaw,ite_eq_right hz],?_,?_⟩
  · intro e z hz
    let f : Chart m N := achart V(m) (g (e.val.symm z))
    have hx : g (e.val.symm z) ∈ f.val.source := mem_chart_source _ _
    let F := f.val ∘ g ∘ e.val.symm
    have hs : ContDiffAt ℝ ∞ F z :=
      ((holomorphic_coordinate_smooth g e f hz hx).of_le (by simp)).restrict_scalars ℝ
    have he := holomorphicRaw_near g b e f hz hx
    have ht : F z ∈ f.val.target := f.val.map_source hx
    obtain ⟨hp,hd,hA⟩ := b.property.2.1 f (F z) ht
    refine ⟨?_,?_,?_⟩
    · have hc : ContDiffAt ℝ ∞
          (ContinuousAlternatingMap.compContinuousLinearMapCLM :
            (V(n) →L[ℝ] V(m)) → (V(m) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (V(n) [⋀^Fin 2]→L[ℝ] ℝ))
          (fderiv ℝ F z) :=
        (ContinuousAlternatingMap.cpolynomialAt_compContinuousLinearMapCLM _).contDiffAt
      exact ((hc.comp z (hs.fderiv_right (m := ∞) (by simp))).clm_apply
        (hp.comp z hs)).congr_of_eventuallyEq he
    · rw [he.extDeriv_eq]
      have hr := extDeriv_pullback (f := F) (𝕜 := ℝ) («ω» := b.val f) (x := z)
        (hp.differentiableAt (by simp)) hs (by simp)
      rw [hd] at hr
      refine hr.trans ?_
      ext v
      rfl
    · let L := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
      have hL : ∀ v : V(n), L *ᵥ v = fderiv ℂ F z v := LinearMap.toMatrix'_mulVec _
      obtain ⟨A,hA,ha⟩ := hA
      refine ⟨Lᴴ * A * L,?_,?_⟩
      · rw [Matrix.IsHermitian,conjTranspose_mul,conjTranspose_mul,
          conjTranspose_conjTranspose,hA.eq,Matrix.mul_assoc]
      intro u v
      rw [holomorphicRaw_eval g b e f hz hx]
      change b.val f (F z) _ = _
      rw [ha,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec (star u) Lᴴ,← star_mulVec,hL,hL]
  intro e k z hz hk u v
  let f : Chart m N := achart V(m) (g (e.val.symm z))
  have hx : g (e.val.symm z) ∈ f.val.source := mem_chart_source _ _
  have ht : g (k.val.symm (k.val (e.val.symm z))) ∈ f.val.source := by rwa [k.val.left_inv hk]
  rw [holomorphicRaw_eval g b e f hz hx,holomorphicRaw_eval g b k f (k.val.map_source hk) ht,
    k.val.left_inv hk,holomorphic_source_change g e k f hz hk hx,holomorphic_source_change g e k f hz hk hx]

/-- Pull back a closed form via the actual complex differential of the map. -/
def holomorphicPull (b : ↥(closedForms m N)) : ↥(closedForms n M) :=
  ⟨holomorphicRaw g b,holomorphicRaw_mem g b⟩

theorem holomorphicPull_eval (b : ↥(closedForms m N)) (e : Chart n M) (f : Chart m N)
    {z : V(n)} (hz : z ∈ e.val.target) (hx : g (e.val.symm z) ∈ f.val.source) (u v : V(n)) :
    (holomorphicPull g b).val e z ![u,v] = b.val f (f.val (g (e.val.symm z)))
      ![fderiv ℂ (f.val ∘ g ∘ e.val.symm) z u,fderiv ℂ (f.val ∘ g ∘ e.val.symm) z v] :=
  holomorphicRaw_eval g b e f hz hx u v

theorem metricMatrix_holomorphicPull (b : ↥(closedForms m N)) (e : Chart n M) (f : Chart m N)
    {z : V(n)} (hz : z ∈ e.val.target) (hx : g (e.val.symm z) ∈ f.val.source) :
    let L := LinearMap.toMatrix' (fderiv ℂ (f.val ∘ g ∘ e.val.symm) z).toLinearMap
    metricMatrix (holomorphicPull g b) e z = Lᴴ * metricMatrix b f (f.val (g (e.val.symm z))) * L := by
  intro L
  have hL : ∀ v : V(n), L *ᵥ v = fderiv ℂ (f.val ∘ g ∘ e.val.symm) z v :=
    LinearMap.toMatrix'_mulVec _
  refine metricMatrix_eq_of_eval _ e fun u v ↦ ?_
  rw [holomorphicPull_eval g b e f hz hx,metricMatrix_eval b f (f.val.map_source hx),
    ← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec (star u) Lᴴ,← star_mulVec,hL,hL]

private theorem holomorphic_pull_smooth (φ : C^∞⟮𝓘(ℝ, V(m)), N; 𝓘(ℝ, ℝ), ℝ⟯) :
    ContMDiff 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (φ ∘ g) := by
  let : IsManifold 𝓘(ℝ, V(n)) ∞ M := real_smooth_manifold
  intro x
  let e := achart V(n) x
  let f := achart V(m) (g x)
  have he : x ∈ e.val.source := mem_chart_source _ _
  have hf : g x ∈ f.val.source := mem_chart_source _ _
  have hx : g (e.val.symm (e.val x)) ∈ f.val.source := by rwa [e.val.left_inv he]
  have hs := ((holomorphic_coordinate_smooth g e f (e.val.map_source he) hx).of_le
    (m := ∞) (by simp)).restrict_scalars ℝ
  have hp : ContDiffAt ℝ ∞ ((φ ∘ f.val.symm) ∘ (f.val ∘ g ∘ e.val.symm)) (e.val x) :=
    (smooth_in_chart φ f (f.val.map_source hx)).comp (f := f.val ∘ g ∘ e.val.symm) (e.val x) hs
  have hm := subset_maximalAtlas (I := 𝓘(ℝ,V(n))) (n := ∞) e.property
  apply ((contMDiffAt_iff_contDiffAt.mpr hp).comp x
    (contMDiffAt_of_mem_maximalAtlas hm he)).congr_of_eventuallyEq
  filter_upwards [e.val.open_source.eventually_mem he,
    g.contMDiff.continuous.continuousAt.tendsto.eventually
      (f.val.open_source.eventually_mem hf)] with y hy hy'
  simp only [Function.comp_apply,e.val.left_inv hy,f.val.left_inv hy']

/-- Exact forms pull back to exact forms with the composed potential. -/
theorem holomorphicPull_ddC (φ : C^∞⟮𝓘(ℝ, V(m)), N; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∃ ψ : C^∞⟮𝓘(ℝ, V(n)), M; 𝓘(ℝ, ℝ), ℝ⟯, (∀ x, ψ x = φ (g x)) ∧
      holomorphicPull g (ddC m N φ) = ddC n M ψ := by
  let ψ : C^∞⟮𝓘(ℝ, V(n)), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨φ ∘ g,holomorphic_pull_smooth g φ⟩
  refine ⟨ψ,fun _ ↦ rfl,?_⟩
  apply closedForm_ext
  intro e z hz
  let f := achart V(m) (g (e.val.symm z))
  have hx : g (e.val.symm z) ∈ f.val.source := mem_chart_source _ _
  have he : ψ ∘ e.val.symm =ᶠ[𝓝 z] (φ ∘ f.val.symm) ∘ (f.val ∘ g ∘ e.val.symm) := by
    filter_upwards [holomorphic_coordinate_near g e f hz hx] with y hy
    simp only [Function.comp_apply,f.val.left_inv hy.2]
    rfl
  ext u
  have hu : u = ![u 0,u 1] := by funext i; fin_cases i <;> rfl
  rw [hu,holomorphicPull_eval g _ e f hz hx,ddC_apply φ f (f.val.map_source hx),
    ddC_apply ψ e hz,← Function.comp_def (dC (Fin n)),
    ((he.fderiv (𝕜 := ℝ)).fun_comp (dC (Fin n))).extDeriv_eq]
  exact (extDeriv_dC_comp_complex (F := f.val ∘ g ∘ e.val.symm)
    ((smooth_in_chart φ f (f.val.map_source hx)).of_le (by simp))
    ((holomorphic_coordinate_smooth g e f hz hx).of_le (by simp)) _ _).symm

private def pullLinear : ↥(closedForms m N) →ₗ[ℝ] ↥(closedForms n M) where
  toFun := holomorphicPull g
  map_add' a b := by
    apply closedForm_ext
    intro e z hz
    ext u
    change _ = (holomorphicPull g a).val e z u + (holomorphicPull g b).val e z u
    simp only [holomorphicPull,holomorphicRaw,ite_eq_left hz]
    rfl
  map_smul' r b := by
    apply closedForm_ext
    intro e z hz
    ext u
    change _ = r • (holomorphicPull g b).val e z u
    simp only [holomorphicPull,holomorphicRaw,ite_eq_left hz]
    rfl

/-- Pullback on the real (1,1) quotient is independent of the representative. -/
def holomorphicPullClass : H11 m N →ₗ[ℝ] H11 n M :=
  (ddC m N).range.liftQ ((classOf n M).comp (pullLinear g)) (by
    rintro a ⟨φ,rfl⟩
    change classOf n M (holomorphicPull g (ddC m N φ)) = 0
    obtain ⟨ψ,_,he⟩ := holomorphicPull_ddC g φ
    rw [← map_zero (classOf n M),class_eq_iff]
    exact ⟨ψ,by rw [he,zero_add]⟩)

theorem holomorphicPullClass_apply (a : ↥(closedForms m N)) :
    holomorphicPullClass g (classOf m N a) = classOf n M (holomorphicPull g a) :=
  congrArg (classOf n M) (show (pullLinear g) a = holomorphicPull g a from rfl)

end KAWA
