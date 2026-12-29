module

public import LeanGeometry.KahlerRicciFlow.InitialJets
public import LeanGeometry.KahlerRicciFlow.TimePrimitive
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.Duhamel.FrozenPositiveDefinite
import all LeanGeometry.KahlerRicciFlow.InitialJets
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Module

/-!
# Prolongation of a parabolic system by its spatial derivative

For the higher local estimates in Tosatti, KAWA, Theorem 3.11, p. 23.
The prolonged field pairs the original field with its full real spatial
derivative. The principal matrix is unchanged. Differentiating it produces
one correction linear in the derivative of the prolonged field.
-/

public section
noncomputable section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Topology
open DifferentialGeometry.Analysis.Parabolic.Euclidean

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {ι : Type*} [Fintype ι] {F Z : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "EU" => EuclideanSpace ℝ ι
local notation "M" => Matrix ι ι ℝ
local notation "V" => (F × (EU →L[ℝ] F))
local notation "D" => (EU →L[ℝ] V)
local notation "b(" i ")" => (EuclideanSpace.basisFun ι ℝ i)

/-- The auxiliary equation uses the value of the prolonged field alone. -/
@[expose] def prolongAux (Y : Z × V → (EU →L[ℝ] Z)) (q : Z × V × D) : EU →L[ℝ] Z :=
  Y (q.1,q.2.1)

/-- First-order source of the prolonged equation. The original source
uses the derivative stored in the prolonged value. Its spatial derivative
is given by the chain rule, and the sum is the coefficient correction. -/
@[expose] def prolongSource (a : Z → M) (P : Z × V → F) (Y : Z × V → (EU →L[ℝ] Z))
    (q : Z × V × D) : V :=
  let p := (q.1,q.2.1)
  (P p,
    (fderiv ℝ P p).comp ((Y p).prod q.2.2) +
      ∑ i, ∑ j, ((fderiv ℝ (fun z ↦ a z i j) q.1).comp (Y p)).smulRight
        ((q.2.2 b(i)).2 b(j)))

theorem contDiff_prolongAux {Y : Z × V → (EU →L[ℝ] Z)} (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (prolongAux Y) :=
  hY.comp (contDiff_fst.prodMk contDiff_snd.fst)

private theorem entry_smooth {a : Z → M} (ha : ContDiff ℝ ∞ a) (i j : ι) :
    ContDiff ℝ ∞ (fun z ↦ a z i j) := by
  change ContDiff ℝ ∞ (fun z ↦ (a z : ι → ι → ℝ)) at ha
  exact contDiff_pi.mp (contDiff_pi.mp ha i) j

theorem contDiff_prolongSource {a : Z → M} {P : Z × V → F} {Y : Z × V → (EU →L[ℝ] Z)}
    (ha : ContDiff ℝ ∞ a) (hP : ContDiff ℝ ∞ P) (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (prolongSource a P Y) := by
  let π := fun q : Z × V × D ↦ (q.1,q.2.1)
  have hp : ContDiff ℝ ∞ π := contDiff_fst.prodMk contDiff_snd.fst
  have hy := hY.comp hp
  have hd : ContDiff ℝ ∞ (fun q : Z × V × D ↦ q.2.2) := contDiff_snd.snd
  have hpair : ContDiff ℝ ∞ (fun q : Z × V × D ↦ (Y (π q)).prod q.2.2) :=
    (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := EU) (F := Z) (G := V) ℝ).contDiff.comp
      (hy.prodMk hd)
  have h₁ := ((hP.fderiv_right (m := ∞) (by simp)).comp hp).clm_comp hpair
  refine (hP.comp hp).prodMk (h₁.add (ContDiff.sum (fun i _ ↦ ContDiff.sum (fun j _ ↦ ?_))))
  have h₂ := ((entry_smooth ha i j).fderiv_right (m := ∞) (by simp))
  exact ((h₂.comp contDiff_fst).clm_comp hy).smulRight
    ((hd.clm_apply contDiff_const).snd.clm_apply contDiff_const)

private theorem pair_second_at {u : EU → F} {x : EU} (hu : ContDiffAt ℝ 3 u x)
    (v w : EU) :
    fderiv ℝ (fderiv ℝ (fun z ↦ (u z, fderiv ℝ u z))) x v w =
      (fderiv ℝ (fderiv ℝ u) x v w, fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v w) := by
  let g := fun z ↦ (u z,fderiv ℝ u z)
  have h : ContDiffAt ℝ 2 g x := (hu.of_le (by norm_num)).prodMk (hu.fderiv_right (by norm_num))
  have he (L : V →L[ℝ] F) : fderiv ℝ (fderiv ℝ (L ∘ g)) x v w =
      L (fderiv ℝ (fderiv ℝ g) x v w) := by
    have h' := congrArg (fun A : EU [×2]→L[ℝ] F ↦ A ![v,w])
      (L.iteratedFDeriv_comp_left (i := 2) h le_rfl)
    simpa [iteratedFDeriv_two_apply] using h'
  apply Prod.ext
  · exact (he (ContinuousLinearMap.fst ℝ _ _)).symm
  · let L := ContinuousLinearMap.snd ℝ F (EU →L[ℝ] F)
    have h' := congrArg (fun A : EU [×2]→L[ℝ] (EU →L[ℝ] F) ↦ A ![v,w])
      (L.iteratedFDeriv_comp_left (i := 2) h le_rfl)
    have he' : fderiv ℝ (fderiv ℝ (L ∘ g)) x v w = L (fderiv ℝ (fderiv ℝ g) x v w) := by
      simpa [iteratedFDeriv_two_apply] using h'
    exact he'.symm

private theorem hessian_entry_derivative {u : EU → F} {x : EU} (hu : ContDiffAt ℝ 3 u x)
    (v w : EU) :
    HasFDerivAt (fun z ↦ fderiv ℝ (fderiv ℝ u) z v w)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v w) x := by
  let H := fderiv ℝ (fderiv ℝ u)
  let B := fderiv ℝ H x
  have h₂ := hu.fderiv_right (m := 2) (by norm_num)
  have h₃ := (h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have hd (a b : EU) : HasFDerivAt (fun z ↦ H z a b)
      ((ContinuousLinearMap.apply ℝ F b).comp
        ((ContinuousLinearMap.apply ℝ (EU →L[ℝ] F) a).comp B)) x :=
    (ContinuousLinearMap.apply ℝ F b).hasFDerivAt.comp x
      ((ContinuousLinearMap.apply ℝ (EU →L[ℝ] F) a).hasFDerivAt.comp x h₃)
  have hs (a b c : EU) : B a b c = B a c b := by
    have he : (fun z ↦ H z b c) =ᶠ[𝓝 x] (fun z ↦ H z c b) :=
      (hu.eventually (by simp)).mono fun _ hz ↦ (hz.isSymmSndFDerivAt (by norm_num)).eq b c
    have hh := he.fderiv_eq (𝕜 := ℝ)
    rw [(hd b c).fderiv, (hd c b).fderiv] at hh
    exact congrArg (fun L ↦ L a) hh
  have he : (ContinuousLinearMap.apply ℝ F w).comp
      ((ContinuousLinearMap.apply ℝ (EU →L[ℝ] F) v).comp B) = B v w := by
    ext r
    change B r v w = B v w r
    exact (congrArg (fun L ↦ L w) ((h₂.isSymmSndFDerivAt (by norm_num)).eq r v)).trans
      (hs v r w)
  exact he ▸ hd v w

private theorem lap_pair {u : EU → F} {x : EU} (hu : ContDiffAt ℝ 3 u x) (A : M) :
    matrixLap A (fderiv ℝ (fderiv ℝ (fun z ↦ (u z, fderiv ℝ u z))) x) =
      (matrixLap A (fderiv ℝ (fderiv ℝ u) x),
        matrixLap A (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)) := by
  apply Prod.ext <;> simp only [matrixLap, pair_second_at hu, Prod.fst_sum, Prod.snd_sum,
    Prod.smul_fst, Prod.smul_snd]

private theorem derivative_lap {a : Z → M} {u : EU → F} {y : EU → Z} {x : EU}
    {A : EU →L[ℝ] Z} (ha : ContDiff ℝ ∞ a) (hu : ContDiffAt ℝ 3 u x)
    (hy : HasFDerivAt y A x) :
    HasFDerivAt (fun z ↦ matrixLap (a (y z)) (fderiv ℝ (fderiv ℝ u) z))
      (matrixLap (a (y x)) (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) +
        ∑ i, ∑ j, ((fderiv ℝ (fun z ↦ a z i j) (y x)).comp A).smulRight
          (fderiv ℝ (fderiv ℝ u) x b(i) b(j))) x := by
  unfold matrixLap
  simp only [← Finset.sum_add_distrib]
  refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
  have ha' := ((entry_smooth ha i j).differentiable (by simp) (y x)).hasFDerivAt
  exact (ha'.comp x hy).fun_smul (hessian_entry_derivative hu b(i) b(j))

private theorem derivative_rhs {a : Z → M} {P : Z × V → F} {Y : Z × V → (EU →L[ℝ] Z)}
    {u : EU → F} {y : EU → Z} {x : EU} (ha : ContDiff ℝ ∞ a)
    (hP : ContDiff ℝ ∞ P) (hu : ContDiffAt ℝ 3 u x) (hy : DifferentiableAt ℝ y x)
    (hd : fderiv ℝ y x = Y (y x,u x,fderiv ℝ u x)) :
    let v := fun z ↦ (u z, fderiv ℝ u z)
    HasFDerivAt (fun z ↦ matrixLap (a (y z)) (fderiv ℝ (fderiv ℝ u) z) +
      P (y z,u z,fderiv ℝ u z))
      ((matrixLap (a (y x)) (fderiv ℝ (fderiv ℝ v) x) +
        prolongSource a P Y (y x,v x,fderiv ℝ v x)).2) x := by
  intro v
  have hy' : HasFDerivAt y (Y (y x,v x)) x := hd ▸ hy.hasFDerivAt
  have hv := (hu.differentiableAt (by norm_num)).hasFDerivAt.prodMk
    ((hu.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hv' : HasFDerivAt v (fderiv ℝ v x) x := hv.differentiableAt.hasFDerivAt
  have hp := (hP.differentiable (by simp) (y x,v x)).hasFDerivAt.comp x (hy'.prodMk hv')
  have hh := (derivative_lap ha hu hy').add hp
  rw [lap_pair hu]
  have he : fderiv ℝ v x = (fderiv ℝ u x).prod (fderiv ℝ (fderiv ℝ u) x) := hv.fderiv
  rw [he] at hh ⊢
  rw [add_assoc, add_comm (∑ _, _) _] at hh
  exact hh

variable {T : ℝ} {U : Set (EuclideanSpace ℝ ι)} {u : ℝ → EuclideanSpace ℝ ι → F}
  {y : ℝ → EuclideanSpace ℝ ι → Z}
local notation "J" => Icc (0 : ℝ) T

/-- The real derivative belongs to the same joint smoothness class,
including the initial and terminal time faces. -/
theorem LocallySmoothOnProduct.pair_derivative
    (hu : LocallySmoothOnProduct J U u) (hU : IsOpen U) :
    LocallySmoothOnProduct J U (fun t z ↦ (u t z,fderiv ℝ (u t) z)) := by
  intro t z ht hz
  obtain ⟨f,hf,he⟩ := hu t z ht hz
  obtain ⟨g,hg,he'⟩ := hu.fderiv_space hU t z ht hz
  exact ⟨fun p ↦ (f p,g p),hf.prodMk hg,he.prodMk he'⟩

private theorem derivative_in_time {a : Z → M} {P : Z × V → F} {Y : Z × V → (EU →L[ℝ] Z)}
    (ha : ContDiff ℝ ∞ a) (hP : ContDiff ℝ ∞ P) (hT : 0 < T) (hU : IsOpen U)
    (hu : LocallySmoothOnProduct J U u) (hy : LocallySmoothOnProduct J U y)
    {t : ℝ} {x : EU} (ht : t ∈ J) (hx : x ∈ U)
    (he : ∀ z ∈ U, HasDerivWithinAt (fun r ↦ u r z)
      (matrixLap (a (y t z)) (fderiv ℝ (fderiv ℝ (u t)) z) +
        P (y t z,u t z,fderiv ℝ (u t) z)) J t)
    (hd : fderiv ℝ (y t) x = Y (y t x,u t x,fderiv ℝ (u t) x)) :
    let v := fun r z ↦ (u r z, fderiv ℝ (u r) z)
    HasDerivWithinAt (fun r ↦ fderiv ℝ (u r) x)
      ((matrixLap (a (y t x)) (fderiv ℝ (fderiv ℝ (v t)) x) +
        prolongSource a P Y (y t x,v t x,fderiv ℝ (v t) x)).2) J t := by
  intro v
  have h₂ := hU.contDiffOn_iff.mp (hu.contDiffOn_slice hU ht) hx
  have h₃ := hU.contDiffOn_iff.mp (hy.contDiffOn_slice hU ht) hx
  have hsp := derivative_rhs ha hP (h₂.of_le (by simp)) (h₃.differentiableAt (by simp)) hd
  have htime := ((timeSmooth (hu.fderiv_space hU) hx).differentiableOn (by simp) t ht).hasDerivWithinAt
  have heq : (fun z ↦ derivWithin (fun r ↦ u r z) J t) =ᶠ[𝓝 x]
      (fun z ↦ matrixLap (a (y t z)) (fderiv ℝ (fderiv ℝ (u t)) z) +
        P (y t z,u t z,fderiv ℝ (u t) z)) :=
    (hU.eventually_mem hx).mono fun z hz ↦ (he z hz).derivWithin (uniqueDiffOn_Icc hT t ht)
  rw [derivWithin_fderiv hu (uniqueDiffOn_Icc hT) hU ht hx, heq.fderiv_eq, hsp.fderiv] at htime
  exact htime

/-- The prolonged system has the very same auxiliary field and principal
matrix. The equation for the auxiliary derivative uses only the value of
the prolonged field. No parabolic estimate or ellipticity hypothesis is
needed for this identity. -/
theorem prolong_equation (a : Z → M) (P : Z × V → F) (Y : Z × V → (EU →L[ℝ] Z))
    (ha : ContDiff ℝ ∞ a) (hP : ContDiff ℝ ∞ P) (hY : ContDiff ℝ ∞ Y)
    (hT : 0 < T) (hU : IsOpen U)
    (hu : LocallySmoothOnProduct J U u) (hy : LocallySmoothOnProduct J U y)
    (he : ∀ t ∈ J, ∀ z ∈ U, HasDerivWithinAt (fun r ↦ u r z)
      (matrixLap (a (y t z)) (fderiv ℝ (fderiv ℝ (u t)) z) +
        P (y t z,u t z,fderiv ℝ (u t) z)) J t)
    (hd : ∀ t ∈ J, ∀ z ∈ U, fderiv ℝ (y t) z = Y (y t z,u t z,fderiv ℝ (u t) z)) :
    let v := fun t z ↦ (u t z, fderiv ℝ (u t) z)
    LocallySmoothOnProduct J U v ∧
    ContDiff ℝ ∞ (prolongSource a P Y) ∧
    ContDiff ℝ ∞ (prolongAux Y) ∧
    (∀ t ∈ J, ∀ z ∈ U, HasDerivWithinAt (fun r ↦ v r z)
      (matrixLap (a (y t z)) (fderiv ℝ (fderiv ℝ (v t)) z) +
        prolongSource a P Y (y t z,v t z,fderiv ℝ (v t) z)) J t) ∧
    (∀ t ∈ J, ∀ z ∈ U,
      fderiv ℝ (y t) z = prolongAux Y (y t z,v t z,fderiv ℝ (v t) z)) := by
  intro v
  refine ⟨hu.pair_derivative hU,contDiff_prolongSource ha hP hY,
    contDiff_prolongAux hY,?_,hd⟩
  intro t ht x hx
  have h := (he t ht x hx).prodMk
    (derivative_in_time ha hP hT hU hu hy ht hx (he t ht) (hd t ht x hx))
  have h₃ : ContDiffAt ℝ 3 (u t) x :=
    (hU.contDiffOn_iff.mp (hu.contDiffOn_slice hU ht) hx).of_le (by simp)
  have hv : matrixLap (a (y t x)) (fderiv ℝ (fderiv ℝ (v t)) x) =
      (matrixLap (a (y t x)) (fderiv ℝ (fderiv ℝ (u t)) x),
      matrixLap (a (y t x)) (fderiv ℝ (fderiv ℝ (fderiv ℝ (u t))) x)) := lap_pair h₃ _
  rw [hv] at h ⊢
  exact h

end KAWA
