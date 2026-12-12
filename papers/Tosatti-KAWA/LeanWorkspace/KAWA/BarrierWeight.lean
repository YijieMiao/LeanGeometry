module

public import LeanWorkspace.KAWA.SingularNormalization
public import LeanWorkspace.KAWA.SingularPotential
public import LeanWorkspace.KAWA.SingularTrace
public import LeanWorkspace.KAWA.ScalarApplication

/-! # Real weights and extended barriers. Only the finite germs enter the Hessian. -/

public section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "M(" m ")" => Matrix (Fin m) (Fin m) ℂ
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ}

open scoped ComplexOrder MatrixOrder
variable {χ : ↥(closedForms n X)} {ε S : ℝ} {u : X → ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯

omit [IsManifold 𝓘(ℂ, V(n)) ω X] [CompactSpace X] [T2Space X] in
theorem singular_weight_hessian (ψ : X → WithBot ℝ) (b : ℝ)
    (hs : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x)
    (hp : ∀ x, 0 < u x ↔ ψ x ≠ ⊥)
    (he : ∀ x, ψ x ≠ ⊥ → ∀ᶠ y in 𝓝 x, Real.log (u y) = (ψ y).unbotD 0 - b)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → ψ (e.val.symm z) ≠ ⊥ →
      ε • metricMatrix w₀ e z ≤ metricMatrix (w₀ + T • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z)) :
    (∀ x, 0 < u x → ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ u) x) ∧
    ∀ (e : Chart n X) z, z ∈ e.val.target → 0 < u (e.val.symm z) →
      ε • metricMatrix w₀ e z ≤ metricMatrix (w₀ + T • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ u) ∘ e.val.symm)) z) := by
  constructor
  · intro x hx
    have h := (hp x).mp hx
    exact ((hs x h).2.sub (contMDiffAt_const (c := b))).congr_of_eventuallyEq (he x h)
  intro e z hz hx
  have h := (hp _).mp hx
  let g := (fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm
  have hg : (Real.log ∘ u) ∘ e.val.symm =ᶠ[𝓝 z] (fun y ↦ g y - b) :=
    (e.val.symm.continuousAt hz).eventually (he _ h)
  have hf : fderiv ℝ (fun y ↦ g y - b) = fderiv ℝ g := funext fun _ ↦ fderiv_sub_const b
  rw [(hg.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ),hf]
  exact hbar e z hz h

omit [IsManifold 𝓘(ℂ, V(n)) ω X] [CompactSpace X] [T2Space X] in
theorem singular_weight_data (ψ : X → WithBot ℝ) (hψ : UpperSemicontinuous ψ) (hneg : ∀ x, ψ x ≤ 0)
    (hs : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → ψ (e.val.symm z) ≠ ⊥ →
      ε • metricMatrix w₀ e z ≤ metricMatrix (w₀ + T • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z)) :
    let u := singularExp ∘ ψ
    Continuous u ∧ (∀ x, 0 ≤ u x) ∧ (∀ x, u x ≤ 1) ∧
    (∀ x, 0 < u x → ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ u) x) ∧
    ∀ (e : Chart n X) z, z ∈ e.val.target → 0 < u (e.val.symm z) →
      ε • metricMatrix w₀ e z ≤ metricMatrix (w₀ + T • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ u) ∘ e.val.symm)) z) := by
  intro u
  have hc := continuous_singularExp_of_upperSemicontinuous hψ (fun x hx ↦ (hs x hx).1)
  have hp : ∀ x, 0 < u x ↔ ψ x ≠ ⊥ := fun _ ↦ singularExp_pos_iff
  refine ⟨hc,fun _ ↦ singularExp_nonneg _,fun x ↦ singularExp_le_one_iff.mpr (hneg x),
    singular_weight_hessian ψ 0 hs hp ?_ hbar⟩
  intro x hx
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds ((hp x).mpr hx))] with y hy
  have h : (Real.log (u y) : WithBot ℝ) = ψ y := log_singularExp_of_pos hy
  rw [← h,WithBot.unbotD_coe,sub_zero]

end KAWA
