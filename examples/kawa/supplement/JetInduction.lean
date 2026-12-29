module

public import JetStep
public import JetPair
public import ProlongCutoff
public import ProlongNorm

/-!
# Interior real derivative estimates of every finite order

At the induction step pair the unknown with its full spatial derivative.
The new system has the same symbol on a smaller cylinder. Half the
requested delay is used to estimate this pair, the other half serves
the subsequent induction. With delay zero, the differentiated profile
is the actual initial trace on the strictly smaller closed ball.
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

variable {ι : Type} [Fintype ι]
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
theorem spatial_jet_bounds (k : ℕ) (K : Set M) (hk : IsCompact K)
    (hK : ∀ A ∈ K, A.PosDef) (a : Z → M) (P : Src → F) (Y : Src → (EU →L[ℝ] Z))
    (ha : ContDiff ℝ ∞ a) (hP : ContDiff ℝ ∞ P) (hY : ContDiff ℝ ∞ Y)
    (Q : Wt → F) (hq : ContDiff ℝ 1 Q)
    (hew : ∀ z v c w, c^2 • P (z,v,w) = Q ((z,v,c),c • w))
    (o : EU) (r : ℝ) (L : ℝ≥0) :
    ∀ᶠ R : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), ∃ W : ℝ≥0, 0 < W ∧
      ∀ d : ℝ≥0, ∀ b : EU → F, (∀ z ∈ B(o,r), ContDiffAt ℝ ∞ b z) →
      ∀ B : ℝ≥0, ∃ C : ℝ≥0, ∀ x : EU, B(x,R) ⊆ B(o,r) →
      ∀ T : ℝ≥0, 0 < T → T ≤ W → ∀ U : Set EU, IsOpen U → B(x,R) ⊆ U →
      ∀ (G : ℝ → EU → F) (y : ℝ → EU → Z),
      LocallySmoothOnProduct J(T) U G → LocallySmoothOnProduct J(T) U y →
      (∀ t ∈ J(T), ∀ z ∈ U, HasDerivWithinAt (fun s ↦ G s z)
        (matrixLap (a (y t z)) H(G t,z) + P (y t z,G t z,fderiv ℝ (G t) z)) J(T) t) →
      (∀ t ∈ J(T), ∀ z ∈ U, fderiv ℝ (y t) z = Y (y t z,G t z,fderiv ℝ (G t) z)) →
      SymbolBounds K L (cylinder x R T) (fun t z ↦ a (y t z)) →
      JetBounds B (cylinder x R T) G y →
      (d = 0 → ∀ z ∈ B(x,R), G 0 z = b z) →
      ∀ t : ℝ, d ≤ t → t ≤ T → ∀ j ≤ k, ‖iteratedFDeriv ℝ j (G t) x‖ ≤ C := by
  induction k generalizing F with
  | zero =>
    filter_upwards with R
    refine ⟨1,zero_lt_one,?_⟩
    intro d b _ B
    refine ⟨B,?_⟩
    intro x _ T _ _ U _ _ G y _ _ _ _ _ hg _ t ht ht' j hj
    rw [Nat.eq_zero_of_le_zero hj,norm_iteratedFDeriv_zero]
    exact hg.norm (parabolicPoint t x)
      ⟨⟨d.coe_nonneg.trans ht,ht'⟩,Metric.mem_closedBall_self R.coe_nonneg⟩
  | succ k ih =>
    have hstep := cylinder_gain K hk hK P Q hq hew o r L
    have hhalf : Tendsto (fun R : ℝ≥0 ↦ R / 2) (𝓝[>] (0 : ℝ≥0)) (𝓝[>] (0 : ℝ≥0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have h : ContinuousAt (fun R : ℝ≥0 ↦ R / 2) 0 := by fun_prop
        simpa using h.continuousWithinAt (s := Ioi 0) |>.tendsto
      · filter_upwards [self_mem_nhdsWithin] with R hR
        exact half_pos hR
    have hind := ih (prolongSource a P Y) (prolongAux Y)
      (contDiff_prolongSource ha hP hY) (contDiff_prolongAux hY)
      (prolongCutoff a P Y) ((contDiff_prolongCutoff ha hP hY).of_le (by simp))
      (fun z v c w ↦ prolongSource_sq_smul a P Y z v w c)
    filter_upwards [hstep,hhalf.eventually hind,self_mem_nhdsWithin] with R hs hi hR
    change 0 < R at hR
    obtain ⟨W,hW,h⟩ := hi
    refine ⟨min (R^2) W,lt_min (pow_pos hR 2) hW,?_⟩
    intro d b hb B
    obtain ⟨C,hC⟩ := hs (d/2) b (fun z hz ↦ (hb z hz).of_le (by simp)) B
    let b₁ := fun z ↦ (b z,fderiv ℝ b z)
    obtain ⟨C₁,hC₁⟩ := h (d/2) b₁
      (fun z hz ↦ (hb z hz).prodMk ((hb z hz).fderiv_right (by simp))) (max B C)
    refine ⟨max B C₁,?_⟩
    intro x hx T hT hTW U hU hxU G y hG hy he hd hsym hg hinit t ht ht' j hj
    have ht₀ := d.coe_nonneg.trans ht
    rcases j with _ | j
    · rw [norm_iteratedFDeriv_zero]
      exact (hg.norm (parabolicPoint t x) ⟨⟨ht₀,ht'⟩,Metric.mem_closedBall_self R.coe_nonneg⟩).trans
        (NNReal.coe_le_coe.mpr (le_max_left _ _))
    let s := d/2
    have hdT : d ≤ T := NNReal.coe_le_coe.mp (ht.trans ht')
    have hsT : s < T := (div_le_div_of_nonneg_right hdT zero_le).trans_lt (half_lt_self hT)
    have his (hs : s = 0) : d = 0 := by
      by_contra hn
      exact (half_pos (pos_of_ne_zero hn)).ne' hs
    obtain ⟨hl,hh⟩ := hC x hx T hT (hTW.trans (min_le_left _ _)) U hU hxU G y
      _ hG he hsym hg (hinit ∘ his)
    have htU : B(x,R/2) ⊆ B(x,R) :=
      Metric.closedBall_subset_closedBall (NNReal.coe_le_coe.mpr (half_le_self zero_le))
    let v := fun l z ↦ (G l z,fderiv ℝ (G l) z)
    have hinit' (h₀ : s = 0) (z : EU) (hz : z ∈ B(x,R/2)) : v (s+0 : ℝ) z = b₁ z := by
      have hmem : z ∈ Metric.ball x (R:ℝ) :=
        Metric.closedBall_subset_ball (NNReal.coe_lt_coe.mpr (half_lt_self hR)) hz
      have heq : G 0 =ᶠ[𝓝 z] b := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with z' hz'
        exact hinit (his h₀) z' (Metric.ball_subset_closedBall hz')
      rw [h₀,NNReal.coe_zero,zero_add]
      exact Prod.ext heq.self_of_nhds (heq.fderiv_eq (𝕜 := ℝ))
    obtain ⟨hv,_,_,hv₁,hv₂⟩ := prolong_equation a P Y ha hP hY (NNReal.coe_pos.mpr hT)
      hU hG hy he hd
    have hts : (s:ℝ) ≤ t - s := by
      apply le_sub_iff_add_le.mpr
      rwa [← NNReal.coe_add,show s+s = d from add_halves d]
    have hts' : t - s ≤ ((T-s : ℝ≥0):ℝ) := by
      rw [NNReal.coe_sub hsT.le]
      exact sub_le_sub ht' le_rfl
    have hb' := hC₁ x (htU.trans hx) (T-s) (tsub_pos_of_lt hsT)
      (tsub_le_self.trans (hTW.trans (min_le_right _ _))) U hU (htU.trans hxU)
      (fun l ↦ v (s+l)) (fun l ↦ y (s+l)) (suffix_smooth hsT hv) (suffix_smooth hsT hy)
      (fun l hl' z hz ↦ suffix_hasDerivWithinAt hsT (hv₁ _ (suffix_mapsTo hsT hl') z hz))
      (fun l hl' z hz ↦ hv₂ _ (suffix_mapsTo hsT hl') z hz)
      (hsym.suffix_half hsT hR) (hg.suffix_pair hsT hR hl hh)
      hinit' _ hts hts' j (Nat.le_of_succ_le_succ hj)
    rw [show (s:ℝ)+(t-s) = t from add_comm _ _ |>.trans (sub_add_cancel _ _)] at hb'
    exact (norm_iteratedFDeriv_succ_le_pair hU (hxU (Metric.mem_closedBall_self R.coe_nonneg))
      (hG.contDiffOn_slice hU ⟨ht₀,ht'⟩) j).trans
      (hb'.trans (NNReal.coe_le_coe.mpr (le_max_right _ _)))

end KAWA.OpenDomain
