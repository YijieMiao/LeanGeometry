module

public import JetFields
import all OpenInitial

/-!
# One step of parabolic regularity on a closed cylinder

Use a fixed initial profile at the left endpoint or a time cutoff after
a delay. The spatial gradient is Lipschitz for parabolic distance on
the inner cylinder. The real Hessian is bounded there as well.
-/

public section
noncomputable section
namespace KAWA.OpenDomain
open Matrix Set Filter KAWA.Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2100000

variable {ι : Type*} [Fintype ι]
  {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
local notation "EU" => EuclideanSpace ℝ ι
local notation "M" => Matrix ι ι ℝ
local notation "D" => EU →L[ℝ] F
local notation "H(" g "," z ")" => fderiv ℝ (fderiv ℝ g) z
local notation "J(" t ")" => Icc (0 : ℝ) (t : ℝ)
local notation "PP" => ParabolicPoint EU
local notation "B(" x "," R ")" => Metric.closedBall x (R : ℝ)

variable [DecidableEq ι] [Nonempty ι]
local notation "Src" => Z × F × D
local notation "Wt" => (Z × F × ℝ) × D

omit [DecidableEq ι] [Nonempty ι] [FiniteDimensional ℝ F] [FiniteDimensional ℝ Z] in
private theorem scaled_profile (Q : Wt → F) (hQ : ContDiff ℝ 1 Q) :
    ∃ P : (Z × F × ℝ × D × F) × D → F, ContDiff ℝ 1 P ∧
      ∀ (z : Z) (u : F) (c : ℝ) (v : D) (f : F) (w : D),
        P ((z,u,c,v,f),c • (w-v)) = Q ((z,u,c),c • w) + c^2 • f := by
  refine ⟨fun p ↦ Q ((p.1.1,p.1.2.1,p.1.2.2.1),p.2 + p.1.2.2.1 • p.1.2.2.2.1) +
    p.1.2.2.1^2 • p.1.2.2.2.2,?_,?_⟩
  · fun_prop
  · intro z u c v f w
    simp only [smul_sub,sub_add_cancel]

theorem cylinder_gain (K : Set M) (hk : IsCompact K) (hK : ∀ A ∈ K, A.PosDef)
    (P : Src → F) (Q : Wt → F) (hq : ContDiff ℝ 1 Q)
    (hew : ∀ z v c w, c^2 • P (z,v,w) = Q ((z,v,c),c • w))
    (o : EU) (r : ℝ) (L : ℝ≥0) :
    ∀ᶠ R : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), ∀ d : ℝ≥0, ∀ b : EU → F,
      (∀ z ∈ B(o,r), ContDiffAt ℝ 3 b z) →
      ∀ B : ℝ≥0, ∃ C : ℝ≥0, ∀ x : EU, B(x,R) ⊆ B(o,r) →
      ∀ T : ℝ≥0, 0 < T → T ≤ R^2 → ∀ U : Set EU, IsOpen U → B(x,R) ⊆ U →
      ∀ (G : ℝ → EU → F) (y : ℝ → EU → Z) (a : ℝ → EU → M),
      LocallySmoothOnProduct J(T) U G →
      (∀ t ∈ J(T), ∀ z ∈ U, HasDerivWithinAt (fun s ↦ G s z)
        (matrixLap (a t z) H(G t,z) + P (y t z,G t z,fderiv ℝ (G t) z)) J(T) t) →
      SymbolBounds K L (cylinder x R T) a →
      JetBounds B (cylinder x R T) G y →
      (d = 0 → ∀ z ∈ B(x,R), G 0 z = b z) →
      let S := {p ∈ cylinder x (R/2) T | (d:ℝ) ≤ p.time}
      LipschitzOnWith C (fun p ↦ fderiv ℝ (G p.time) p.space) S ∧
      ∀ p ∈ S, ‖H(G p.time,p.space)‖ ≤ C := by
  obtain ⟨P₁,hP₁,hq₁⟩ := scaled_profile Q hq
  obtain ⟨δ,hδ,h⟩ := squared_system_hessian K hk hK P₁ hP₁
  have hsq : Tendsto (fun R : ℝ≥0 ↦ R^2) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ≥0) (x := 𝓝 0)).pow 2
  have hlim : Tendsto (fun R : ℝ≥0 ↦ gain (1/2) (R^2) * L) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_apply,zero_mul] using
      ((gain_tendsto (α := 1/2) (by norm_num)).comp hsq).mul_const L
  have hsmall : ∀ᶠ R : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), gain (1/2) (R^2) * L < δ :=
    (hlim.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hδ)
  filter_upwards [hsmall,Ioo_mem_nhdsGT zero_lt_one] with R hR hR'
  intro d b hb
  obtain ⟨E,hE⟩ := profile_lower K hk L o r b hb
  obtain ⟨J₀,hJ⟩ := initial_control K hk L (α := 1/2) (by norm_num) o r b hb
  obtain ⟨W,hW⟩ := exists_semi_cutoff (E := EU) (half_lt_self hR'.1) d
  intro B
  obtain ⟨J₁,hJ₁⟩ := (show ContDiffOn ℝ 1 (fderiv ℝ b) B(o,r) from
    fun z hz ↦ ((hb z hz).fderiv_right (by norm_num)).contDiffWithinAt).exists_lipschitzOnWith
      one_ne_zero (convex_closedBall o r) (isCompact_closedBall o r)
  let A₀ := max (2 * B) B
  let L₀ := max (2 * L) L
  let Y := max A₀ (max A₀ (max W (max E E)))
  let N := max Y (max L₀ (max W (max W (max W (max W (A₀+E))))))
  let B₁ := N + L + (B + E) + W
  obtain ⟨M₀,hM⟩ := h B₁
  refine ⟨M₀ + max J₀ J₁,?_⟩
  intro x hx T hT hTR U hU hxe G y A hG htG hA₀ hg hi S'
  have ht₁ : T ≤ 1 := hTR.trans (pow_le_one₀ zero_le hR'.2.le)
  let S := cylinder x R T
  let a := fun p : PP ↦ A p.time p.space
  have ha : MapsTo a S K := fun p hp ↦ hA₀.mem p hp
  have hz' : ∀ p ∈ S, p.space ∈ Metric.closedBall o r := fun _ h ↦ hx h.2
  obtain ⟨hb₀,hb₁,hb₂,hb₃⟩ := hE S hz' a ha hA₀.entries
  have hbH := (hJ S hz' a ha hA₀.entries).2.1
  obtain ⟨χ,c,hχ,_,_,hct,hsp,hχ₀,_,hzer,hone,hχb⟩ := hW x
  obtain ⟨⟨hc,hcl⟩,⟨hc',_⟩,⟨h₁,h₁l⟩,h₂,_⟩ := hχb T ht₁
  let u := fun l y ↦ G l y - b y
  let v := fun l y ↦ χ l y ^ 2 • u l y
  let f := fun l z ↦ P (y l z,G l z,fderiv ℝ (G l) z) + matrixLap (A l z) H(b,z)
  let Y₁ : PP → Z × F × ℝ × D × F := fun p ↦ (y p.time p.space,G p.time p.space,
    χ p.time p.space,fderiv ℝ b p.space,matrixLap (a p) H(b,p.space))
  have hi' := Controlled.of_lipschitz hg.aux hg.auxLip
  have ha' := Controlled.of_lipschitz hA₀.norm hA₀.lip
  have hg' := Controlled.of_lipschitz hg.norm hg.lip
  have hu := ctrl_sub hg' hb₀
  have hD := (hi'.prodMk (hg'.prodMk (hc.prodMk (hb₁.prodMk hb₂)))).prodMk
      (ha'.prodMk (hc.prodMk (hc'.prodMk (h₁.prodMk (h₂.prodMk hu)))))
  have him : ∀ p ∈ S, ContDiffAt ℝ 2 (G p.time) p.space :=
    fun p hp ↦ (hU.contDiffOn_iff.mp (hG.contDiffOn_slice hU hp.1) (hxe hp.2)).of_le (by simp)
  have hbp (p : PP) (hp : p ∈ S) := hb p.space (hz' p hp)
  have h₀ (y : EU) (hy : y ∈ Metric.closedBall x (R : ℝ)) : v 0 y = 0 := by
    rcases eq_or_ne d 0 with hd | hd
    · simp [v,u,hi hd y hy]
    · simp [v,hzer (pos_of_ne_zero hd)]
  have hvs (l : ℝ) (_ : l ∈ J(T)) : tsupport (v l) ⊆ Metric.ball x (R : ℝ) := by
    intro y hy
    by_contra hh
    have hm : y ∉ tsupport (χ l) := fun h ↦ hh (hsp l h)
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hy
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hm] with z hz
    simp [v,hz]
  obtain ⟨hcv,hj,_,hu₂,hχ₂⟩ := squared_profile hU hT hG x hxe χ (hχ.of_le (by simp))
    b (fun y hy ↦ (hb y (hx hy)).of_le (by norm_num))
  have hAb : L ≤ B₁ := le_add_right (le_add_right (le_add_left le_rfl))
  have hWb : W ≤ B₁ := le_add_left le_rfl
  have hbe : B + E ≤ B₁ := le_add_right (le_add_left le_rfl)
  have hA (p : PP) (hp : p ∈ S) (i j : ι) : |a p i j| ≤ B₁ := by
    rw [← Real.norm_eq_abs]
    exact (Matrix.norm_apply_le_norm (a p)).trans ((hA₀.norm p hp).trans
      (NNReal.coe_le_coe.mpr hAb))
  have hpert (i j : ι) :=
    (control_sub_center x (α := 1/2) (by norm_num) hTR (hA₀.entries i j)).mono
      Subset.rfl hR.le
  have hLip : LipschitzOnWith B₁ (fun p ↦ u p.time p.space) S :=
    (hg.lip.sub hb₃).weaken hbe
  have hu' (p) (hp : p ∈ S) : ‖u p.time p.space‖ ≤ B₁ :=
    (norm_sub_le _ _).trans ((add_le_add (hg.norm p hp) (hb₀.1 p hp)).trans
      (by rw [← NNReal.coe_add]; exact NNReal.coe_le_coe.mpr hbe))
  have hdu (p) (hp : p ∈ S) : ‖(show D from fderiv ℝ (u p.time) p.space)‖ ≤ B₁ := by
    unfold u
    rw [fderiv_fun_sub ((him p hp).differentiableAt (by norm_num))
      ((hbp p hp).differentiableAt (by norm_num))]
    exact (norm_sub_le _ _).trans ((add_le_add (hg.deriv p hp) (hb₁.1 p hp)).trans
      (by rw [← NNReal.coe_add]; exact NNReal.coe_le_coe.mpr hbe))
  have hNB : N ≤ B₁ := le_add_right (le_add_right (le_add_right le_rfl))
  have hctr := hA₀.mem (parabolicPoint 0 x) ⟨⟨le_rfl,T.coe_nonneg⟩,Metric.mem_closedBall_self R.coe_nonneg⟩
  have hscale (p) (hp : p ∈ S) : χ p.time p.space^2 • f p.time p.space =
      P₁ (Y₁ p,χ p.time p.space • fderiv ℝ (u p.time) p.space) := by
    unfold f u Y₁
    rw [smul_add,hew,fderiv_fun_sub ((him p hp).differentiableAt (by norm_num))
      ((hbp p hp).differentiableAt (by norm_num)),hq₁]
  have hh := hM x R T hT ht₁ _ hctr A χ c u f Y₁
    (fun p hp ↦ hK _ (ha hp)) hA hpert h₀ hvs hcv hj
    (fun p hp ↦ ⟨(hχ₂ p hp).1,hu₂ p hp,(hct _ _).hasDerivWithinAt,
      equation_sub (him p hp) (hbp p hp) (htG _ hp.1 _ (hxe hp.2))⟩)
    hscale (hD.mono Subset.rfl hNB)
    (fun p _ ↦ hχ₀ _ _) (fun p hp ↦ (h₁.1 p hp).trans (NNReal.coe_le_coe.mpr hWb))
    hu' hdu (hcl.weaken hWb) (h₁l.weaken hWb) hLip
  have hm : S' ⊆ S := fun p hp ↦ ⟨hp.1.1,Metric.closedBall_subset_closedBall
    (NNReal.coe_le_coe.mpr (half_le_self zero_le)) hp.1.2⟩
  have he (p : PP) (hp : p ∈ S') : v p.time =ᶠ[𝓝 p.space] u p.time := by
    filter_upwards [hone p.time hp.2 p.space hp.1.2] with q hq
    simp [v,hq]
  constructor
  · have hbL : LipschitzOnWith (max J₀ J₁) (fun p ↦ fderiv ℝ b p.space) S' := by
      apply LipschitzOnWith.weaken _ (le_max_right J₀ J₁)
      refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
      exact (hJ₁.dist_le_mul _ (hz' _ (hm hp)) _ (hz' _ (hm hq))).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) J₁.coe_nonneg)
    have hcomp := (hh.1.mono (show S' ⊆ _ from fun _ hp ↦ ⟨hp.1.1,mem_univ _⟩)).add hbL
    have heq (p : PP) (hp : p ∈ S') :
        fderiv ℝ (v p.time) p.space + fderiv ℝ b p.space = fderiv ℝ (G p.time) p.space := by
      rw [(he p hp).fderiv_eq (𝕜 := ℝ)]
      unfold u
      rw [fderiv_fun_sub ((him _ (hm hp)).differentiableAt (by norm_num))
        ((hbp _ (hm hp)).differentiableAt (by norm_num)),sub_add_cancel]
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
    rw [← heq _ hp,← heq _ hq]
    exact hcomp.dist_le_mul p hp q hq
  intro p hp
  have hv : ‖H(v p.time,p.space)‖ ≤ M₀ := hh.2.1 p (hm hp)
  have hbb : ‖H(b,p.space)‖ ≤ (max J₀ J₁ : ℝ≥0) :=
    (hbH.1 p (hm hp)).trans (NNReal.coe_le_coe.mpr (le_max_left _ _))
  have heq : H(v p.time,p.space) = H(G p.time,p.space) - H(b,p.space) :=
    (((he p hp).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)).trans
      (hessian_sub (him _ (hm hp)) (hbp _ (hm hp)))
  rw [← sub_add_cancel H(G p.time,p.space) H(b,p.space),← heq,NNReal.coe_add]
  exact (norm_add_le _ _).trans (add_le_add hv hbb)

end KAWA.OpenDomain
