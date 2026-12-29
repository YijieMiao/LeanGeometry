module

public import ERealLocal
public import ELogSymbol

/-! # Real smoothness for the log determinant equation -/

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

open scoped ComplexOrder Matrix.Norms.Elementwise
variable {m : ℕ}
local notation "Mat" => Matrix (Fin m) (Fin m) ℂ
local notation "D₂" => (E →L[ℝ] E →L[ℝ] ℝ)

/-- The local logarithmic determinant equation. The real Hessian enters
linearly before the logarithm, with a positive elliptic symbol at c. -/
theorem log_equation_regular (hn : 1 ≤ n) (ha : 0 < α) (hb : α < 1)
    (ho : IsOpen U) (f : E → ℝ) (hf : ContDiffOn ℝ 2 f U)
    (hh : ∃ C : ℝ, ∀ x ∈ U, ∀ y ∈ U,
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ C * ‖x-y‖ ^ α)
    (c : E) (hc : c ∈ U) (A : E → Mat) (L : D₂ →L[ℝ] Mat) (g : E → ℝ)
    (hA : ContDiffOn ℝ ∞ A U) (hg : ContDiffOn ℝ ∞ g U)
    (he : ∀ x ∈ U, Real.log (A x + L (fderiv ℝ (fderiv ℝ f) x)).det.re = g x)
    (hp : (A c + L (fderiv ℝ (fderiv ℝ f) c)).PosDef)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (hs : ∀ H : D₂, ((A c + L (fderiv ℝ (fderiv ℝ f) c))⁻¹ * L H).trace.re =
      ∑ i, ∑ j, M i j * H (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j)) :
    ContDiffAt ℝ ∞ f c := by
  let p := (c,fderiv ℝ (fderiv ℝ f) c)
  let R := fun z : E × D₂ ↦ A z.1 + L z.2
  let G := fun z : E × D₂ ↦ Real.log (R z).det.re - g z.1
  have hR (z : E × D₂) (hz : z.1 ∈ U) : ContDiffAt ℝ ∞ R z :=
    ((hA.contDiffAt (ho.mem_nhds hz)).comp z contDiffAt_fst).add
      (L.contDiff.contDiffAt.comp z contDiffAt_snd)
  have hd : ContinuousAt (fun z ↦ (R z).det.re) p :=
    Complex.continuous_re.continuousAt.comp (by
      have he : ContDiffAt ℝ ∞ (fun X : Mat ↦ X.det) (R p) := by
        have hi : ContDiffAt ℝ ∞ (fun X : Mat ↦ (X : Fin m → Fin m → ℂ)) (R p) :=
          contDiffAt_id
        simp only [Matrix.det_apply']
        exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦
          contDiffAt_pi.mp (contDiffAt_pi.mp hi (σ i)) i)
      exact (he.comp p (hR p hc)).continuousAt)
  have hG : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ G z := by
    filter_upwards [show ∀ᶠ z in 𝓝 p, z.1 ∈ U from (continuousAt_fst (p := p)).eventually (ho.eventually_mem hc),
      hd.eventually_ne (show (R p).det.re ≠ 0 from (Complex.pos_iff.mp hp.det_pos).1.ne')]
      with z hz hne
    exact ((smooth_log_matrix hne).comp z (hR z hz)).sub
      ((hg.contDiffAt (ho.mem_nhds hz)).comp z contDiffAt_fst)
  refine smooth_real_local hn ha hb ho f hf hh c hc G hG
    (fun y hy ↦ sub_eq_zero.mpr (he y hy)) hM ?_
  intro H
  have hD := (hG.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ p + t • ((0:E),H)) ((0:E),H) 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const ((0:E),H)).const_add p
  have hdG := hD.comp_hasDerivAt_of_eq 0 hline (by rw [zero_smul,add_zero])
  have hd' : HasDerivAt (fun t : ℝ ↦ G (p + t • ((0:E),H)))
      ((A c + L (fderiv ℝ (fderiv ℝ f) c))⁻¹ * L H).trace.re 0 := by
    simpa only [G,R,p,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_zero,add_zero,map_add,map_smul,add_assoc] using!
      (real_log_variation hp (L H)).sub_const (g c)
  exact (hdG.unique hd').trans (hs H)

end KAWA.Elliptic
