module

public import ImplicitShift
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Implicit parameter branches for potentials in a real chart

Pull the parameter equation back along a real linear chart equivalence
before taking the implicit branch. Its continuity in the potential-domain
norm follows from smoothness. The comparison identity on the half-open
unit slab then gives the required centre values on each smaller closed slab.
-/

public section
namespace KAWA.LocalShift
open Set Filter LeanGeometry
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 2000000

private theorem coordinates {E V Z G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {T : ℝ}
    (L : E ≃L[ℝ] V) (u : Z) (F : Z → G) (D₀ : Z ≃L[ℝ] G)
    (hF : ContDiffAt ℝ ∞ F u)
    (hd : ∀ z, ‖D₀.symm (fderiv ℝ F u z) - z‖ ≤ (1/2 : ℝ) * ‖z‖)
    (v : Z → V → ℝ → ℝ) (x : V) (hT : T < 1)
    (h : ∃ Ψ : E × Z → G, ContDiffAt ℝ ∞ Ψ (0,u) ∧
      (∀ w, Ψ (0,w) = F w) ∧
      ∀ᶠ y in 𝓝 ((0 : E),u), Ψ y = F u → ∀ t ∈ Ico (0 : ℝ) 1,
        v y.2 (L (L.symm x)) t = v u (L (L.symm x + y.1)) t) :
    ∃ (b : V → Z) (Φ : V × Z → G), b 0 = u ∧
      (fun w ↦ Φ (0,w)) =ᶠ[𝓝 u] F ∧ ContDiffAt ℝ ∞ Φ (0,u) ∧ ContinuousAt b 0 ∧
      ∀ᶠ a in 𝓝 0, Φ (a,b a) = Φ (0,b 0) ∧ ∀ t : ↥(Icc (0 : ℝ) T),
        v (b a) x t.val = v u (x+a) t.val := by
  refine h.elim fun Ψ hΨ => ?_
  let A := fun z : V × Z => (L.symm z.1,z.2)
  let Φ := Ψ ∘ A
  have e₀ (w : Z) : Φ (0,w) = F w := by
    change Ψ (L.symm 0,w) = _
    rw [map_zero,hΨ.2.1]
  have he : (fun w => Φ (0,w)) =ᶠ[𝓝 u] F := Eventually.of_forall e₀
  have hA : ContDiffAt ℝ ∞ A (0,u) :=
    (L.symm.contDiff.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd
  have hΦ : ContDiffAt ℝ ∞ Φ (0,u) := by
    apply ContDiffAt.comp _ _ hA
    change ContDiffAt ℝ ∞ Ψ (L.symm 0,u)
    rw [map_zero]
    exact hΨ.1
  refine (exists_smooth_residual_branch D₀ F u hF hd Φ he hΦ).elim fun b hb => ?_
  have hc := hb.2.1.continuousAt
  refine ⟨b,Φ,hb.1,he,hΦ,hc,?_⟩
  have ht : Tendsto (fun a : V => (L.symm a,b a)) (𝓝 0) (𝓝 ((0 : E),u)) := by
    have h' : ContinuousAt (fun a : V => (L.symm a,b a)) 0 :=
      L.symm.continuous.continuousAt.prodMk hc
    simpa only [map_zero,hb.1] using h'.tendsto
  filter_upwards [ht.eventually hΨ.2.2,hb.2.2.1] with a ha hres
  refine ⟨hres.trans ((e₀ (b 0)).trans (congrArg F hb.1)).symm,?_⟩
  intro t
  have hval := ha hres t.val ⟨t.property.1,t.property.2.trans_lt hT⟩
  simpa only [map_add,ContinuousLinearEquiv.apply_symm_apply] using hval

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {α T : ℝ}
  {ι : Type*} [Fintype ι]

local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "D" => (potentialDomain s e K U α)
local notation "G" => (chartForcing s e K α)

/-- An admissible local equation produces the exact translation witnesses. -/
theorem exists_shift_branch (L : EU ≃L[ℝ] V)
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hcov : ∀ y, ∃ i ∈ s, y ∈ (e i).val.source ∧ (e i).val y ∈ interior (K i))
    (hα : 0 < α) (u : ↥D) (F : ↥D → ↥G) (D₀ : ↥D ≃L[ℝ] ↥G)
    (hF : ContDiffAt ℝ ∞ F u)
    (hd : ∀ z, ‖D₀.symm (fderiv ℝ F u z) - z‖ ≤ (1/2 : ℝ) * ‖z‖)
    (i : ↥s) (x : V) (hT : T < 1)
    (h : ∃ Ψ : EU × ↥D → ↥G, ContDiffAt ℝ ∞ Ψ (0,u) ∧
      (∀ w, Ψ (0,w) = F w) ∧
      ∀ᶠ y in 𝓝 ((0 : EU),u), Ψ y = F u → ∀ t ∈ Ico (0 : ℝ) 1,
        potentialValue y.2 ((e i).val.symm (L (L.symm x)), t) =
          potentialValue u ((e i).val.symm (L (L.symm x + y.1)), t)) :
    ∃ (b : V → ↥D) (Φ : V × ↥D → ↥G), b 0 = u ∧
      (fun w ↦ Φ (0,w)) =ᶠ[𝓝 u] F ∧ ContDiffAt ℝ ∞ Φ (0,u) ∧ ContinuousAt b 0 ∧
      ∀ᶠ a in 𝓝 0, Φ (a,b a) = Φ (0,b 0) ∧ ∀ t : ↥(Icc (0 : ℝ) T),
        potentialValue (b a) ((e i).val.symm x,t.val) =
          potentialValue u ((e i).val.symm (x+a),t.val) := by
  let : CompleteSpace ↥D := potentialDomain_complete hcov hα ho hk
  exact coordinates (Z := ↥D) («G» := ↥G) L u F D₀ hF hd
    (fun w y t => potentialValue w ((e i).val.symm y,t)) x hT h

end KAWA.LocalShift
