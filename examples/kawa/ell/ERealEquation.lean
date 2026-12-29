module

public import EFrame
public import EAugment
public import EJetConstraint

/-! # Local smoothness of a nonlinear real Hessian equation

At the center only, the derivative in the Hessian variable must be a
positive definite matrix. The equation may also depend smoothly on
the position. A quadratic coordinate row encodes that dependence. -/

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

local notation "D₁" => (E →L[ℝ] ℝ)
local notation "D₂" => (E →L[ℝ] D₁)

private theorem recover_system (hn : 1 ≤ n) (ha : 0 < α) (hb : α < 1) (ho : IsOpen U)
    (hu : isLocallyHolderCkAlpha 1 α u U)
    (R : W ≃L[ℝ] (D₁ × ℝ)) (c : E) (hc : c ∈ U) (M : E → D₂)
    (G : E × D₂ → ℝ) (hG : ContDiff ℝ ∞ G) (he : ∀ x ∈ U, G (x,M x) = 0)
    {ι : Type} [Fintype ι] (a : ι → E) (hsp : ∀ ℓ : D₁, (∀ i, ℓ (a i) = 0) → ℓ = 0)
    (h : ∀ A : D₂, fderiv ℝ G (c,M c) (0,A) = ∑ i, A (a i) (a i))
    (hm : ∀ x ∈ U, ∀ v w, M x v w = M x w v)
    (hr : ∀ x ∈ U, ∀ v, R (fderiv ℝ u x v) = ((M x - M c) v, ⟪x-c,v⟫_ℝ)) :
    ∃ V ∈ 𝓝 c, IsOpen V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ u V := by
  let L (i : ι) := (ContinuousLinearMap.apply ℝ ℝ (a i)).comp
    ((ContinuousLinearMap.fst ℝ D₁ ℝ).comp R.toContinuousLinearMap)
  let T := (ContinuousLinearMap.snd ℝ D₁ ℝ).comp R.toContinuousLinearMap
  have hz : fderiv ℝ u c = 0 := by
    ext1 v
    apply R.injective
    simp [hr c hc]
  obtain ⟨F,b,hF,hb',hFM⟩ := jet_constraint R c (M c) G hG a h
  have hzero (x : E) (hx : x ∈ U) : F (fderiv ℝ u x) = 0 :=
    (hFM _ _ _ (hr x hx)).trans (he x hx)
  refine smooth_of_trace_constraint hn ha hb ho hu hc hz hF hzero a L T ?_ ?_ ?_ b hb'
  · intro A hL hT
    ext1 x
    apply R.injective
    rw [zero_apply, map_zero]
    refine Prod.ext (hsp _ (fun i ↦ ?_)) ?_
    · exact congrArg (fun p : D₁ ↦ p x) (hsp ((L i).comp A) (hL i))
    · exact congrArg (fun p : D₁ ↦ p x) (hsp (T.comp A) hT)
  · intro x hx i j
    change (R (fderiv ℝ u x (a j))).1 (a i) = (R (fderiv ℝ u x (a i))).1 (a j)
    simp only [hr x hx, sub_apply, hm x hx (a j) (a i), hm c hc (a j) (a i)]
  intro x hx v
  exact congrArg Prod.snd (hr x hx v)


/-- Interior smoothness of a positive elliptic second-order scalar equation
with a C² solution whose real Hessian is Hölder. -/
theorem smooth_real_equation (hn : 1 ≤ n) (ha : 0 < α) (hb : α < 1) (ho : IsOpen U)
    (f : E → ℝ) (hf : ContDiffOn ℝ 2 f U)
    (hh : ∃ C : ℝ, ∀ x ∈ U, ∀ y ∈ U,
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ C * ‖x-y‖ ^ α)
    (c : E) (hc : c ∈ U) (G : E × D₂ → ℝ) (hG : ContDiff ℝ ∞ G)
    (he : ∀ x ∈ U, G (x,fderiv ℝ (fderiv ℝ f) x) = 0)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (h : ∀ H : D₂, fderiv ℝ G (c,fderiv ℝ (fderiv ℝ f) c) (0,H) =
      ∑ i, ∑ j, A i j * H (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j)) :
    ∃ V ∈ 𝓝 c, IsOpen V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ f V := by
  let m := Module.finrank ℝ (D₁ × ℝ)
  let R : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (D₁ × ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  obtain ⟨u,hu,hr,hu'⟩ := augment_gradient ho ha hb c R f hf hh
  obtain ⟨a,hsp,ht⟩ := symbol_frame hA
  have hm (x : E) (hx : x ∈ U) : IsSymmSndFDerivAt ℝ f x :=
    (hf.contDiffAt (ho.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  obtain ⟨V,hV,hvo,hvu,hf'⟩ := recover_system hn ha hb ho hu R c hc
    (fderiv ℝ (fderiv ℝ f)) G hG he a hsp (fun H ↦ (h H).trans (ht H)) hm hr
  exact ⟨V,hV,hvo,hvu,hu' V hvu hvo hf'⟩

end KAWA.Elliptic
