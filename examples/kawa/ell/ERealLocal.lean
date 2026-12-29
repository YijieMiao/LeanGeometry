module

public import ERealEquation
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # A local Hessian equation near a positive elliptic jet -/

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

open scoped Manifold
local notation "D₂" => (E →L[ℝ] E →L[ℝ] ℝ)

private theorem extend_germ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {p : Z} (G : Z → ℝ) (hg : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ G z) :
    ∃ H : Z → ℝ, ContDiff ℝ ∞ H ∧ G =ᶠ[𝓝 p] H := by
  obtain ⟨S,hS,hso,hp⟩ := mem_nhds_iff.mp hg
  obtain ⟨O,hW,hgW,hWU,_⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := p)) hso (singleton_subset_iff.mpr hp)
  obtain ⟨χ,hχ,hzero,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := ⊤) 𝓘(ℝ,Z) isClosed_singleton (t := O) (by rwa [hW.interior_eq])
  have hsm : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.mp χ.contMDiff
  refine ⟨fun x ↦ χ x * G x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ closure O
    · exact hsm.contDiffAt.mul (hS (hWU hx))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hx] with y hy
    rw [hzero y (fun h ↦ hy (subset_closure h)), zero_mul]
  filter_upwards [hχ.filter_mono (nhds_le_nhdsSet (mem_singleton p))] with y hy
  rw [hy,one_mul]

/-- The smooth defining function need only be defined and smooth near the
central jet. All equations and derivatives are restricted back to that germ. -/
theorem smooth_real_local (hn : 1 ≤ n) (ha : 0 < α) (hb : α < 1) (ho : IsOpen U)
    (f : E → ℝ) (hf : ContDiffOn ℝ 2 f U)
    (hh : ∃ C : ℝ, ∀ x ∈ U, ∀ y ∈ U,
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ C * ‖x-y‖ ^ α)
    (c : E) (hc : c ∈ U) (G : E × D₂ → ℝ)
    (hG : ∀ᶠ z in 𝓝 (c,fderiv ℝ (fderiv ℝ f) c), ContDiffAt ℝ ∞ G z)
    (he : ∀ x ∈ U, G (x,fderiv ℝ (fderiv ℝ f) x) = 0)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (h : ∀ H : D₂, fderiv ℝ G (c,fderiv ℝ (fderiv ℝ f) c) (0,H) =
      ∑ i, ∑ j, A i j * H (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j)) :
    ContDiffAt ℝ ∞ f c := by
  obtain ⟨H,hH,hGH⟩ := extend_germ G hG
  have hD : ContinuousAt (fderiv ℝ (fderiv ℝ f)) c :=
    ((hf.fderiv_of_isOpen ho (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
      ho le_rfl).continuousAt (ho.mem_nhds hc)
  have hv : ∀ᶠ x in 𝓝 c, H (x,fderiv ℝ (fderiv ℝ f) x) = 0 := by
    filter_upwards [ho.eventually_mem hc, (continuousAt_id.prodMk hD).eventually hGH]
      with x hx hEq
    exact hEq.symm.trans (he _ hx)
  obtain ⟨V,hV,hvo,hcv⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hc) hv)
  have hsub : V ⊆ U := fun _ hx ↦ (hV hx).1
  obtain ⟨C,hC⟩ := hh
  obtain ⟨_,ht,_,_,hs⟩ := smooth_real_equation hn ha hb hvo f (hf.mono hsub)
    ⟨C,fun _ hx _ hy ↦ hC _ (hsub hx) _ (hsub hy)⟩ c hcv H hH
    (fun _ hx ↦ (hV hx).2) hA (fun A ↦ by rw [← hGH.fderiv_eq]; exact h A)
  exact hs.contDiffAt ht

end KAWA.Elliptic
