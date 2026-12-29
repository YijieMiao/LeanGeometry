module

public import FrozenEndpoint
public import CutoffError
import LeanGeometry.Geometry.Complex.ChartMaximum
import all LeanGeometry.Geometry.Complex.ChartHessian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# An interior time modulus from a spatial Lipschitz estimate

This is a local parabolic auxiliary estimate for Tosatti, KAWA, Theorem
3.11, p. 23. Sherman and Weinkove (arXiv:1107.1853, §5) obtain spatial
estimates via an elliptic argument. Here a quadratic barrier estimates the
time modulus for a scalar nondivergence equation directly.

Take h = √(t-s). A spatial maximum of the penalized solution lies within
distance h of the chosen centre at every time, by spatial Lipschitz control.
At a positive-time maximum the trace of the principal matrix bounds the
time derivative. Large time increments are controlled by the value bound.
No regularity outside the prescribed open ball or time interval is used.
-/

noncomputable section
namespace KAWA.Interior
open Set Filter Matrix
open scoped Topology RealInnerProductSpace NNReal
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "EU" => EuclideanSpace ℝ ι
local notation "M" => Matrix ι ι ℝ

omit [DecidableEq ι] in
private theorem quadratic_max {u : EU → ℝ} {y : EU} {δ : ℝ}
    (hu : ContDiffAt ℝ 2 u y) (x : EU)
    (hm : IsLocalMax (fun z => u z - δ * ‖z-x‖ ^ 2) y) (v : EU) :
    fderiv ℝ (fderiv ℝ u) y v v ≤ δ * (2 * ‖v‖ ^ 2) := by
  obtain ⟨D,hd,hd'⟩ := KAWA.line_second_deriv hu v
  let p := fun r : ℝ => y + r • v
  have hp (r : ℝ) : HasDerivAt p v r := by
    simpa only [p,id_eq,one_smul] using ((hasDerivAt_id r).smul_const v).const_add y
  let q := fun r => p r - x
  have hq (r : ℝ) : HasDerivAt q v r := (hp r).sub_const x
  let d := fun r : ℝ => ⟪q r,v⟫ + ⟪v,q r⟫
  have hD (r : ℝ) : HasDerivAt (fun z => ‖q z‖ ^ 2) (d r) r := by
    simpa only [real_inner_self_eq_norm_sq,d] using (hq r).inner ℝ (hq r)
  have hD' : HasDerivAt d (2 * ‖v‖ ^ 2) 0 := by
    have h := hasDerivAt_const (0 : ℝ) v
    simpa only [d,two_mul,inner_zero_left,inner_zero_right,zero_add,add_zero,
      real_inner_self_eq_norm_sq] using
      (((hq 0).inner ℝ h).fun_add (h.inner ℝ (hq 0)))
  refine sub_nonpos.mp (second_deriv_nonpos_at_local_max (f := fun r => u (p r) - δ * ‖q r‖ ^ 2)
    ?_ (hd'.fun_sub (hD'.const_mul δ)) ?_)
  · exact hd.mono fun r hr => hr.fun_sub ((hD r).const_mul δ)
  · have h₀ : p 0 = y := by simp [p]
    have ht : Tendsto p (𝓝 0) (𝓝 y) := h₀ ▸ (hp 0).continuousAt.tendsto
    change ∀ᶠ r in 𝓝 0, u (p r) - δ * ‖p r - x‖ ^ 2 ≤ u (p 0) - δ * ‖p 0 - x‖ ^ 2
    rw [h₀]
    exact ht.eventually hm

private theorem trace_at_max {u : EU → ℝ} {y : EU} {δ A₀ : ℝ} (A : M)
    (hA : A.PosDef) (ha : ∀ i, A i i ≤ A₀) (hδ : 0 ≤ δ)
    (hu : ContDiffAt ℝ 2 u y) (x : EU)
    (hm : IsLocalMax (fun z => u z - δ * ‖z-x‖ ^ 2) y) :
    matrixLap A (fderiv ℝ (fderiv ℝ u) y) ≤ (Fintype.card ι : ℝ) * (δ * (2 * A₀)) := by
  rw [← spd_factorLap A hA,factorLap]
  calc
    _ ≤ ∑ _ : ι, δ * (2 * A₀) := by
      apply Finset.sum_le_sum
      intro i _
      refine (quadratic_max hu x hm _).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hδ)
      rw [spdSqrt_norm_sq A hA,Matrix.inner_toEuclideanCLM]
      simpa [EuclideanSpace.basisFun_apply,dotProduct,Matrix.mulVec] using ha i
    _ = _ := by simp

private theorem time_at_max {g : ℝ → ℝ} {s t z d : ℝ} (hz : z ∈ Ioc s t)
    (hd : HasDerivWithinAt g d (Icc s t) z)
    (hm : ∀ w ∈ Icc s t, g w ≤ g z) : 0 ≤ d := by
  have h₁ : ∀ᶠ w in 𝓝[<] z, s < w := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hz.1)
  have h₂ : ∀ᶠ w in 𝓝[<] z, w < z := self_mem_nhdsWithin
  have h₃ : ∀ᶠ w in 𝓝[<] z, w ∈ Icc s t := by
    filter_upwards [h₁,h₂] with w hw hw' using ⟨hw.le,hw'.le.trans hz.2⟩
  have h := hd.mono_of_mem_nhdsWithin h₃
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl z)).mp h)
  filter_upwards [h₂,h₃] with w hw hw'
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm w hw')) (sub_nonpos.mpr hw.le)

variable {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u f : ℝ → EuclideanSpace ℝ ι → ℝ}
    {x o : EuclideanSpace ℝ ι} {s t h Λ B : ℝ} {L : ℝ≥0}

set_option maxHeartbeats 1300000

private theorem clock_upper (hs : s < t) (hh : 0 < h)
    (hc : ContinuousOn (fun q : ℝ × EU => u q.1 q.2) (Icc s t ×ˢ Metric.closedBall x h))
    (hl : ∀ z ∈ Icc s t, LipschitzOnWith L (u z) (Metric.closedBall x h))
    (hA : ∀ z ∈ Ioc s t, ∀ y ∈ Metric.closedBall x h, (A z y).PosDef)
    (ha : ∀ z ∈ Ioc s t, ∀ y ∈ Metric.closedBall x h, ∀ i, A z y i i ≤ Λ)
    (hf : ∀ z ∈ Ioc s t, ∀ y ∈ Metric.closedBall x h, f z y ≤ B)
    (hu : ∀ z ∈ Ioc s t, ∀ y ∈ Metric.closedBall x h, ContDiffAt ℝ 2 (u z) y)
    (ht : ∀ z ∈ Ioc s t, ∀ y ∈ Metric.closedBall x h,
      HasDerivWithinAt (fun w => u w y)
        (matrixLap (A z y) (fderiv ℝ (fderiv ℝ (u z)) y) + f z y) (Icc s t) z) :
    u t x - u s x ≤ L * h + ((Fintype.card ι : ℝ) *
      (((L : ℝ) + 1) / h * (2 * Λ)) + B + 1) * (t - s) := by
  let δ := ((L : ℝ) + 1) / h
  let c := (Fintype.card ι : ℝ) * (δ * (2 * Λ)) + B + 1
  let g := fun p : ℝ × EU => u p.1 p.2 - δ * ‖(p.2 - x : EU)‖ ^ 2 - c * p.1
  have hnc : Continuous (fun p : ℝ × EU => δ * ‖(p.2 - x : EU)‖ ^ 2) := by fun_prop
  have hct : Continuous (fun p : ℝ × EU => c * p.1) := by fun_prop
  have hg : ContinuousOn g (Icc s t ×ˢ Metric.closedBall x h) :=
    (hc.sub hnc.continuousOn).sub hct.continuousOn
  have hx : x ∈ Metric.closedBall x h := Metric.mem_closedBall_self hh.le
  have ht' : (t,x) ∈ Icc s t ×ˢ Metric.closedBall x h := ⟨⟨hs.le,le_rfl⟩,hx⟩
  obtain ⟨⟨z,y⟩,hz,hm⟩ := (isCompact_Icc.prod (isCompact_closedBall x h)).exists_isMaxOn
    ⟨(t,x),ht'⟩ hg
  have hz' : z ∈ Icc s t := hz.1
  have hy : y ∈ Metric.closedBall x h := hz.2
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hlip : u z y - u z x ≤ L * h := by
    have he := (hl z hz').dist_le_mul y hy x hx
    rw [Real.dist_eq] at he
    exact (le_abs_self _).trans
      (he.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy) L.coe_nonneg))
  have hy' : y ∈ Metric.ball x h := by
    apply Metric.mem_ball.mpr
    by_contra! hle
    have he : ‖(y - x : EU)‖ = h := (dist_eq_norm y x).symm.trans
      (le_antisymm (Metric.mem_closedBall.mp hy) hle)
    have hq : g (z,x) ≤ g (z,y) :=
      hm (show (z,x) ∈ Icc s t ×ˢ Metric.closedBall x h from ⟨hz',hx⟩)
    have hδ' : δ * h ^ 2 = (L + 1) * h := by
      unfold δ
      field_simp
    simp only [g,sub_self,norm_zero,he,zero_pow (by norm_num : 2 ≠ 0),mul_zero,sub_zero,hδ'] at hq
    linarith only [hlip,hq,hh]
  have hz₀ : z = s := by
    by_contra hne
    have hz₀ : z ∈ Ioc s t := ⟨lt_of_le_of_ne hz'.1 (Ne.symm hne),hz'.2⟩
    have hm' : IsLocalMax (fun w => u z w - δ * ‖(w - x : EU)‖ ^ 2) y := by
      change ∀ᶠ w in 𝓝 y, u z w - δ * ‖(w - x : EU)‖ ^ 2 ≤ u z y - δ * ‖(y - x : EU)‖ ^ 2
      filter_upwards [Metric.isOpen_ball.mem_nhds hy'] with w hw
      have hq : g (z,w) ≤ g (z,y) := hm
        (show (z,w) ∈ Icc s t ×ˢ Metric.closedBall x h from
          ⟨hz',Metric.ball_subset_closedBall hw⟩)
      exact (sub_le_sub_iff_right (c * z)).mp hq
    have htrace := trace_at_max _ (hA z hz₀ y hy) (ha z hz₀ y hy) hδ
      (hu z hz₀ y hy) x hm'
    have hd : HasDerivWithinAt (fun w => c * w) c (Icc s t) z := by
      simpa only [id_eq,mul_one] using
        ((hasDerivAt_id z).const_mul c).hasDerivWithinAt (s := Icc s t)
    have hmax := time_at_max hz₀ (((ht z hz₀ y hy).sub_const (δ * ‖(y - x : EU)‖ ^ 2)).fun_sub hd)
      (fun w hw => hm (show (w,y) ∈ Icc s t ×ˢ Metric.closedBall x h from ⟨hw,hy⟩))
    unfold c at hmax
    linarith only [hmax,htrace,hf z hz₀ y hy]
  subst z
  have htx := hm ht'
  change g (t,x) ≤ g (s,y) at htx
  simp only [g,sub_self,norm_zero,zero_pow (by norm_num : 2 ≠ 0),mul_zero,sub_zero] at htx
  change u t x - u s x ≤ L * h + c * (t - s)
  linarith only [htx,hlip,mul_nonneg hδ (sq_nonneg ‖(y - x : EU)‖)]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w g : ℝ → EuclideanSpace ℝ ι → F}

omit [DecidableEq ι] in
private theorem test_lap (l : F →L[ℝ] ℝ) (a : M)
    {v : EU → F} (hv : ContDiffAt ℝ 2 v x) :
    matrixLap a (fderiv ℝ (fderiv ℝ (l ∘ v)) x) =
      l (matrixLap a (fderiv ℝ (fderiv ℝ v) x)) := by
  have h (y z : EU) : fderiv ℝ (fderiv ℝ (l ∘ v)) x y z =
      l (fderiv ℝ (fderiv ℝ v) x y z) := by
    have he := congrArg (fun B : EU [×2]→L[ℝ] ℝ => B ![y,z])
      (l.iteratedFDeriv_comp_left (i := 2) hv le_rfl)
    simpa [iteratedFDeriv_two_apply] using he
  simp only [matrixLap,map_sum,map_smul,h]

private theorem clock_short (hs : s < t) (hh : 0 < h)
    (hc : ContinuousOn (fun q : ℝ × EU => w q.1 q.2) (Icc s t ×ˢ Metric.closedBall x h))
    (hl : ∀ z ∈ Icc s t, LipschitzOnWith L (w z) (Metric.closedBall x h))
    (hA : ∀ z ∈ Ioc s t, ∀ y ∈ Metric.closedBall x h, (A z y).PosDef)
    (ha : ∀ z ∈ Ioc s t, ∀ y ∈ Metric.closedBall x h, ∀ i, A z y i i ≤ Λ)
    (hf : ∀ z ∈ Ioc s t, ∀ y ∈ Metric.closedBall x h, ‖g z y‖ ≤ B)
    (hu : ∀ z ∈ Ioc s t, ∀ y ∈ Metric.closedBall x h, ContDiffAt ℝ 2 (w z) y)
    (ht : ∀ z ∈ Ioc s t, ∀ y ∈ Metric.closedBall x h,
      HasDerivWithinAt (fun r => w r y)
        (matrixLap (A z y) (fderiv ℝ (fderiv ℝ (w z)) y) + g z y) (Icc s t) z) :
    dist (w t x) (w s x) ≤ L * h + ((Fintype.card ι : ℝ) *
      (((L : ℝ) + 1) / h * (2 * Λ)) + B + 1) * (t - s) := by
  obtain ⟨l,hL,he⟩ := exists_dual_vector'' ℝ (w t x - w s x)
  change l (w t x - w s x) = ‖w t x - w s x‖ at he
  rw [dist_eq_norm,← he,map_sub]
  have hLip : LipschitzWith 1 l := ContinuousLinearMap.lipschitzWith_of_opNorm_le hL
  refine clock_upper (u := fun z => l ∘ w z) (f := fun z => l ∘ g z)
    hs hh (l.continuous.comp_continuousOn hc) ?_ hA ha ?_ ?_ ?_
  · intro z hz
    simpa only [one_mul] using hLip.comp_lipschitzOnWith (hl z hz)
  · intro z hz y hy
    exact (le_abs_self _).trans ((l.le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (hf z hz y hy)))
  · intro z hz y hy
    exact l.contDiff.contDiffAt.comp _ (hu z hz y hy)
  · intro z hz y hy
    rw [test_lap l _ (hu z hz y hy),Function.comp_apply,← map_add]
    exact l.hasFDerivAt.comp_hasDerivWithinAt z (ht z hz y hy)

variable {r R N D : ℝ} {I : Set ℝ}

private theorem rescale_clock {n l h d a b t : ℝ} (hh : 0 < h) (hd : h < d)
    (hb : 0 ≤ b) (ht : t = h ^ 2) :
    l * h + (n * ((l+1) / h * (2*a)) + b + 1) * t ≤
      (l + n * ((l+1) * (2*a)) + (b+1) * d) * h := by
  calc
    _ = (l + n * ((l+1) * (2*a)) + (b+1) * h) * h := by
      rw [ht]
      field_simp
      ring
    _ ≤ _ := by gcongr

private theorem clock_ordered
    (hD : 0 ≤ D) (h₁ : 2 * N ≤ D * (R-r))
    (h₂ : L + (Fintype.card ι : ℝ) * (((L : ℝ)+1) * (2*Λ)) + (B+1) * (R-r) ≤ D)
    (hB : 0 ≤ B) (hI : I.OrdConnected)
    (hl : ∀ z ∈ I, LipschitzOnWith L (w z) (Metric.ball o R))
    (hN : ∀ z ∈ I, ∀ y ∈ Metric.ball o R, ‖w z y‖ ≤ N)
    (hA : ∀ z ∈ I, ∀ y ∈ Metric.ball o R, (A z y).PosDef)
    (ha : ∀ z ∈ I, ∀ y ∈ Metric.ball o R, ∀ i, A z y i i ≤ Λ)
    (hf : ∀ z ∈ I, ∀ y ∈ Metric.ball o R, ‖g z y‖ ≤ B)
    (hu : ∀ z ∈ I, ∀ y ∈ Metric.ball o R, ContDiffAt ℝ 2 (w z) y)
    (ht : ∀ z ∈ I, ∀ y ∈ Metric.ball o R,
      HasDerivWithinAt (fun q => w q y)
        (matrixLap (A z y) (fderiv ℝ (fderiv ℝ (w z)) y) + g z y) I z)
    (hr : r < R) (hx : x ∈ Metric.closedBall o r) (hs : s ∈ I) (ht' : t ∈ I) (hst : s ≤ t) :
    dist (w t x) (w s x) ≤ D * Real.sqrt (t-s) := by
  rcases hst.eq_or_lt with he | hst
  · subst t
    simp
  let η := Real.sqrt (t-s)
  have hη : 0 < η := Real.sqrt_pos_of_pos (sub_pos.mpr hst)
  by_cases hsmall : η < R-r
  · have hsub : Metric.closedBall x η ⊆ Metric.ball o R := by
      intro y hy
      exact Metric.mem_ball.mpr ((dist_triangle y x o).trans_lt
        ((add_le_add (Metric.mem_closedBall.mp hy) (Metric.mem_closedBall.mp hx)).trans_lt
          (lt_sub_iff_add_lt.mp hsmall)))
    have hi := hI.out hs ht'
    have hi' : Ioc s t ⊆ I := Ioc_subset_Icc_self.trans hi
    have hLip (z : ℝ) (hz : z ∈ Icc s t) := (hl z (hi hz)).mono hsub
    have hc : ContinuousOn (fun q : ℝ × EU => w q.1 q.2)
        (Icc s t ×ˢ Metric.closedBall x η) :=
      continuousOn_prod_of_continuousOn_lipschitzOnWith' _ L hLip
        (fun y hy z hz => ((ht z (hi hz) y (hsub hy)).mono hi).continuousWithinAt)
    have he := clock_short (A := A) (g := g) hst hη hc hLip
      (fun z hz y hy => hA z (hi' hz) y (hsub hy))
      (fun z hz y hy => ha z (hi' hz) y (hsub hy))
      (fun z hz y hy => hf z (hi' hz) y (hsub hy))
      (fun z hz y hy => hu z (hi' hz) y (hsub hy))
      (fun z hz y hy => (ht z (hi' hz) y (hsub hy)).mono hi)
    exact he.trans ((rescale_clock hη hsmall hB (Real.sq_sqrt (sub_nonneg.mpr hst.le)).symm).trans
      (mul_le_mul_of_nonneg_right h₂ hη.le))
  · have hx' := Metric.closedBall_subset_ball hr hx
    calc
      _ ≤ ‖w t x‖ + ‖w s x‖ := dist_le_norm_add_norm _ _
      _ ≤ N + N := add_le_add (hN t ht' x hx') (hN s hs x hx')
      _ = 2 * N := (two_mul N).symm
      _ ≤ D * (R-r) := h₁
      _ ≤ D * η := mul_le_mul_of_nonneg_left (le_of_not_gt hsmall) hD

/-- A lifespan-independent interior parabolic Lipschitz estimate for
a normed-space-valued solution. The same positive principal matrix acts
on all components. Only its diagonal upper bound is needed. The interval
can be closed, half-open or unbounded and the estimate includes every
endpoint belonging to it. -/
public theorem exists_interior_clock {r R : ℝ} (hr : r < R) (A₀ B₀ N₀ L₀ : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (o : EU) (I : Set ℝ), I.OrdConnected →
      ∀ (A : ℝ → EU → M) (w g : ℝ → EU → F),
      (∀ z ∈ I, LipschitzOnWith L₀ (w z) (Metric.ball o R)) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, ‖w z y‖ ≤ N₀) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, (A z y).PosDef) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, ∀ i, A z y i i ≤ A₀) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, ‖g z y‖ ≤ B₀) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, ContDiffAt ℝ 2 (w z) y) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, HasDerivWithinAt (fun q => w q y)
        (matrixLap (A z y) (fderiv ℝ (fderiv ℝ (w z)) y) + g z y) I z) →
      (∀ s ∈ I, ∀ t ∈ I, ∀ x ∈ Metric.closedBall o r,
        dist (w t x) (w s x) ≤ C * Real.sqrt |t-s|) ∧
      LipschitzOnWith C (fun p : ParabolicPoint EU => w p.time p.space)
        (parabolicCylinder I (Metric.closedBall o r)) := by
  let d := R - r
  have hd : 0 < d := sub_pos.mpr hr
  let b₁ := 2 * (N₀ : ℝ) / d
  let b₂ := (L₀ : ℝ) + (Fintype.card ι : ℝ) * (((L₀ : ℝ) + 1) * (2 * (A₀ : ℝ))) +
    ((B₀ : ℝ) + 1) * d
  let D := max b₁ b₂
  have hD : 0 ≤ D := (show 0 ≤ b₁ by unfold b₁; positivity).trans (le_max_left _ _)
  have h₁ : 2 * (N₀ : ℝ) ≤ D * (R-r) := (div_le_iff₀ hd).mp (le_max_left b₁ b₂)
  have h₂ : b₂ ≤ D := le_max_right _ _
  let C : ℝ≥0 := ⟨D + L₀, add_nonneg hD L₀.coe_nonneg⟩
  refine ⟨C,?_⟩
  intro o I hI A w g hl hN hA ha hf hu ht
  have hclock (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht' : t ∈ I)
      (x : EU) (hx : x ∈ Metric.closedBall o r) :
      dist (w t x) (w s x) ≤ D * Real.sqrt |t-s| := by
    rcases le_total s t with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact clock_ordered hD h₁ h₂ B₀.coe_nonneg hI hl hN hA ha hf hu ht hr hx hs ht' h
    · rw [dist_comm,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
      exact clock_ordered hD h₁ h₂ B₀.coe_nonneg hI hl hN hA ha hf hu ht hr hx ht' hs h
  constructor
  · intro s hs t ht' x hx
    exact (hclock s hs t ht' x hx).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right L₀.coe_nonneg) (Real.sqrt_nonneg _))
  · apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    have hd₁ : Real.sqrt |p.time-q.time| ≤ dist p q := by
      have h := dist_parabolicPoint p.time q.time p.space q.space
      rw [parabolicPoint_time_space, parabolicPoint_time_space] at h
      rw [h,Real.sqrt_eq_rpow]
      exact le_max_left _ _
    have hd₂ : dist p.space q.space ≤ dist p q := le_max_right _ _
    have htime := hclock q.time hq.1 p.time hp.1 p.space hp.2
    have hspace := (hl q.time hq.1).dist_le_mul p.space (Metric.closedBall_subset_ball hr hp.2)
      q.space (Metric.closedBall_subset_ball hr hq.2)
    apply (dist_triangle _ (w q.time p.space) _).trans
    change _ ≤ (D + (L₀ : ℝ)) * dist p q
    rw [add_mul]
    exact add_le_add (htime.trans (mul_le_mul_of_nonneg_left hd₁ hD))
      (hspace.trans (mul_le_mul_of_nonneg_left hd₂ L₀.coe_nonneg))

/-- Uniform control in all lower Hölder norms on the smaller cylinder.
The constant is chosen before the exponent and before the time interval. -/
public theorem exists_interior_control {r R : ℝ} (hr : r < R) (A₀ B₀ N₀ L₀ : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (o : EU) (I : Set ℝ), I.OrdConnected →
      ∀ (A : ℝ → EU → M) (w g : ℝ → EU → F),
      (∀ z ∈ I, LipschitzOnWith L₀ (w z) (Metric.ball o R)) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, ‖w z y‖ ≤ N₀) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, (A z y).PosDef) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, ∀ i, A z y i i ≤ A₀) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, ‖g z y‖ ≤ B₀) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, ContDiffAt ℝ 2 (w z) y) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, HasDerivWithinAt (fun q => w q y)
        (matrixLap (A z y) (fderiv ℝ (fderiv ℝ (w z)) y) + g z y) I z) →
      ∀ α : ℝ≥0, α ≤ 1 → Cutoff.Controlled α C
        (parabolicCylinder I (Metric.closedBall o r)) (fun p => w p.time p.space) := by
  obtain ⟨C,hC⟩ := exists_interior_clock (ι := ι) (F := F) hr A₀ B₀ N₀ L₀
  refine ⟨max (2 * N₀) C,?_⟩
  intro o I hI A w g hl hN hA ha hf hu ht α hα
  have h := (hC o I hI A w g hl hN hA ha hf hu ht).2
  let Q := parabolicCylinder I (Metric.closedBall o r)
  let f := fun p : ParabolicPoint EU => w p.time p.space
  have hb (p : ParabolicPoint EU) (hp : p ∈ Q) : ‖f p‖ ≤ N₀ :=
    hN p.time hp.1 p.space (Metric.closedBall_subset_ball hr hp.2)
  have hz : HolderWith (2 * N₀) 0 (Q.domRestrict f) :=
    holderWith_zero_of_norm_le fun p => hb p p.2
  have hL : LipschitzWith C (Q.domRestrict f) :=
    fun p q => h p.property q.property
  have h₀ : N₀ ≤ 2 * N₀ := by rw [two_mul]; exact le_add_right le_rfl
  exact ⟨fun p hp => (hb p hp).trans (NNReal.coe_le_coe.mpr (h₀.trans (le_max_left _ _))),
    hz.of_le_of_le hL.holderWith (by positivity) hα⟩

end KAWA.Interior
