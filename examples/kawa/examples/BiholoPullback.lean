module

public import BiholoCharts
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Tactic.FinCases

/-! # Pullback of closed real (1,1) forms by a biholomorphism -/

public section
noncomputable section
namespace KAWA
open Set Filter Matrix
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

private def biholoRaw (b : ↥(closedForms n N)) : RawForm n M := by
  classical
  exact fun e z ↦ if z ∈ e.val.target then
    let f := achart V(n) (g (e.val.symm z))
    let F := f.val ∘ g ∘ e.val.symm
    (b.val f (F z)).compContinuousLinearMap (fderiv ℝ F z)
    else 0

private theorem biholoRaw_eval (b : ↥(closedForms n N)) (e : Chart n M) (f : Chart n N)
    {z : V(n)} (hz : z ∈ e.val.target) (hx : g (e.val.symm z) ∈ f.val.source) (u v : V(n)) :
    biholoRaw g b e z ![u,v] = b.val f (f.val (g (e.val.symm z)))
      ![fderiv ℂ (f.val ∘ g ∘ e.val.symm) z u,fderiv ℂ (f.val ∘ g ∘ e.val.symm) z v] := by
  let k : Chart n N := achart V(n) (g (e.val.symm z))
  have hk : g (e.val.symm z) ∈ k.val.source := mem_chart_source _ _
  have hf : k.val.symm (k.val (g (e.val.symm z))) ∈ f.val.source := by rwa [k.val.left_inv hk]
  have hd := (biholo_coordinate_smooth g e k hz hk).differentiableAt (by simp)
  dsimp only [k] at hd
  have he : biholoRaw g b e z ![u,v] = b.val k (k.val (g (e.val.symm z)))
      ![fderiv ℂ (k.val ∘ g ∘ e.val.symm) z u,fderiv ℂ (k.val ∘ g ∘ e.val.symm) z v] := by
    simp only [biholoRaw,ite_eq_left hz,ContinuousAlternatingMap.compContinuousLinearMap_apply,
      hd.fderiv_restrictScalars ℝ]
    congr 1
    ext i : 1
    fin_cases i <;> rfl
  rw [he,b.property.2.2 k f _ (k.val.map_source hk) hf,k.val.left_inv hk,
    biholo_target_change g e k f hz hk hx,biholo_target_change g e k f hz hk hx]

private theorem biholoRaw_near (b : ↥(closedForms n N)) (e : Chart n M) (f : Chart n N)
    {z : V(n)} (hz : z ∈ e.val.target) (hx : g (e.val.symm z) ∈ f.val.source) :
    biholoRaw g b e =ᶠ[𝓝 z] fun y ↦ (b.val f ((f.val ∘ g ∘ e.val.symm) y)).compContinuousLinearMap
      (fderiv ℝ (f.val ∘ g ∘ e.val.symm) y) := by
  filter_upwards [biholo_coordinate_near g e f hz hx] with y hy
  have hd := (biholo_coordinate_smooth g e f hy.1 hy.2).differentiableAt (by simp)
  ext v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv,biholoRaw_eval g b e f hy.1 hy.2,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    hd.fderiv_restrictScalars ℝ]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem biholoRaw_mem (b : ↥(closedForms n N)) : biholoRaw g b ∈ closedForms n M := by
  refine ⟨fun e z hz ↦ by simp only [biholoRaw,ite_eq_right hz],?_,?_⟩
  · intro e z hz
    let f : Chart n N := achart V(n) (g (e.val.symm z))
    have hx : g (e.val.symm z) ∈ f.val.source := mem_chart_source _ _
    let F := f.val ∘ g ∘ e.val.symm
    have hs : ContDiffAt ℝ ∞ F z :=
      ((biholo_coordinate_smooth g e f hz hx).of_le (by simp)).restrict_scalars ℝ
    have he := biholoRaw_near g b e f hz hx
    have ht : F z ∈ f.val.target := f.val.map_source hx
    obtain ⟨hp,hd,hA⟩ := b.property.2.1 f (F z) ht
    refine ⟨?_,?_,?_⟩
    · have hc : ContDiffAt ℝ ∞
          (ContinuousAlternatingMap.compContinuousLinearMapCLM :
            (V(n) →L[ℝ] V(n)) → (V(n) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (V(n) [⋀^Fin 2]→L[ℝ] ℝ))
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
      rw [biholoRaw_eval g b e f hz hx]
      change b.val f (F z) _ = _
      rw [ha,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec (star u) Lᴴ,← star_mulVec,hL,hL]
  intro e k z hz hk u v
  let f : Chart n N := achart V(n) (g (e.val.symm z))
  have hx : g (e.val.symm z) ∈ f.val.source := mem_chart_source _ _
  have ht : g (k.val.symm (k.val (e.val.symm z))) ∈ f.val.source := by rwa [k.val.left_inv hk]
  rw [biholoRaw_eval g b e f hz hx,biholoRaw_eval g b k f (k.val.map_source hk) ht,
    k.val.left_inv hk,biholo_source_change g e k f hz hk hx,biholo_source_change g e k f hz hk hx]

/-- Transport a closed form via the actual complex differential of the map. -/
def biholoPull (b : ↥(closedForms n N)) : ↥(closedForms n M) :=
  ⟨biholoRaw g b,biholoRaw_mem g b⟩

theorem biholoPull_eval (b : ↥(closedForms n N)) (e : Chart n M) (f : Chart n N)
    {z : V(n)} (hz : z ∈ e.val.target) (hx : g (e.val.symm z) ∈ f.val.source) (u v : V(n)) :
    (biholoPull g b).val e z ![u,v] = b.val f (f.val (g (e.val.symm z)))
      ![fderiv ℂ (f.val ∘ g ∘ e.val.symm) z u,fderiv ℂ (f.val ∘ g ∘ e.val.symm) z v] :=
  biholoRaw_eval g b e f hz hx u v

theorem biholoPull_smul (r : ℝ) (b : ↥(closedForms n N)) :
    biholoPull g (r • b) = r • biholoPull g b := by
  apply closedForm_ext
  intro e z hz
  ext v
  change _ = r • (biholoPull g b).val e z v
  simp only [biholoPull,biholoRaw,ite_eq_left hz]
  rfl

theorem metricMatrix_biholoPull (b : ↥(closedForms n N)) (e : Chart n M) (f : Chart n N)
    {z : V(n)} (hz : z ∈ e.val.target) (hx : g (e.val.symm z) ∈ f.val.source) :
    let L := LinearMap.toMatrix' (fderiv ℂ (f.val ∘ g ∘ e.val.symm) z).toLinearMap
    metricMatrix (biholoPull g b) e z = Lᴴ * metricMatrix b f (f.val (g (e.val.symm z))) * L := by
  intro L
  have hL : ∀ v : V(n), L *ᵥ v = fderiv ℂ (f.val ∘ g ∘ e.val.symm) z v :=
    LinearMap.toMatrix'_mulVec _
  refine metricMatrix_eq_of_eval _ e fun u v ↦ ?_
  rw [biholoPull_eval g b e f hz hx,metricMatrix_eval b f (f.val.map_source hx),
    ← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec (star u) Lᴴ,← star_mulVec,hL,hL]

variable [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]

theorem biholoPull_kahler {b : ↥(closedForms n N)} (hb : IsKahler b) :
    IsKahler (biholoPull g b) := by
  intro e z hz v hv
  let f : Chart n N := achart V(n) (g (e.val.symm z))
  have hx : g (e.val.symm z) ∈ f.val.source := mem_chart_source _ _
  rw [biholoPull_eval g b e f hz hx,map_smul]
  apply hb f _ (f.val.map_source hx)
  intro he
  apply hv
  apply biholo_coordinate_injective g e f hz hx
  rwa [map_zero]

end KAWA
