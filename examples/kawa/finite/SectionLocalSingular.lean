module

public import SectionLocalCurvature
public import LeanGeometry.KahlerRicciFlow.SingularMetric

/-! # Smooth convergence and regular points away from the poles of a barrier

The analytic implication in KAWA Theorems 4.3 and 4.5, §4.2.
The hypotheses on the potential are those used for Lemmas 4.10–11.
Identification of its polar set with a null locus requires a geometric existence theorem.
-/

public section
noncomputable section
namespace KAWA
open Complex Matrix Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder Topology ENNReal

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1400000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ


variable {w : ℝ → ↥(closedForms n X)} {T : ℝ}
open TopologicalSpace

open scoped MatrixOrder
variable {χ : ↥(closedForms n X)} {ε : ℝ} {u : X → ℝ}

/-- A single smooth limiting metric on any nonempty open set avoiding the poles.
The metric and curvature estimates come from the barrier inequality. -/
theorem singular_metric_limit (hT : 0 < T) (hb : IsKahler b)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ)
    (hu : Continuous u) (hn : ∀ x, 0 ≤ u x) (h1 : ∀ x, u x ≤ 1)
    (hreg : ∀ x, 0 < u x → ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ u) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → 0 < u (e.val.symm z) →
      ε • metricMatrix b e z ≤ metricMatrix (b + T • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ u) ∘ e.val.symm)) z))
    (hw : IsKahlerRicciFlow b w T) (U : Opens X) [Nonempty U]
    (hU : ∀ x ∈ U, 0 < u x) :
    ∃ a : ↥(closedForms n U), OpenDomain.IsKahler a ∧ SmoothTerminalOn U w T a ∧
      ∀ x ∈ U, x ∉ singularitySet w T := by
  have hc : ∀ K : Set X, IsCompact K → K ⊆ U → ∃ A : ℝ, 0 < A ∧
      ∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ K → ∀ v : V,
        A⁻¹ * b.val e z ![v,I • v] ≤ (w t).val e z ![v,I • v] ∧
        (w t).val e z ![v,I • v] ≤ A * b.val e z ![v,I • v] := by
    intro K hk hs
    obtain ⟨C,hC,h⟩ := singular_metric_on_compact hT hb Ω hχ hu hn h1 hreg hε hbar hk
      (fun x hx ↦ hU x (hs hx))
    exact ⟨C,hC,h w hw⟩
  obtain ⟨a,ha,hs⟩ := local_metric_limit hb hw hT U hc
  exact ⟨a,ha,hs,fun _ hx ↦ notMem_singularitySet_of_smoothTerminalOn hw hT ha hs hx⟩

/-- The singularity set is contained in the polar locus of every such potential. -/
theorem singularitySet_subset_poles (hT : 0 < T) (hb : IsKahler b)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ)
    (hu : Continuous u) (hn : ∀ x, 0 ≤ u x) (h1 : ∀ x, u x ≤ 1)
    (hreg : ∀ x, 0 < u x → ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ u) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → 0 < u (e.val.symm z) →
      ε • metricMatrix b e z ≤ metricMatrix (b + T • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ u) ∘ e.val.symm)) z))
    (hw : IsKahlerRicciFlow b w T) :
    singularitySet w T ⊆ {x | u x = 0} := by
  intro x hx
  show u x = 0
  by_contra h
  let U : Opens X := ⟨{y | 0 < u y},isOpen_lt continuous_const hu⟩
  have hp : x ∈ U := lt_of_le_of_ne (hn x) (Ne.symm h)
  let : Nonempty U := ⟨⟨x,hp⟩⟩
  obtain ⟨_,_,_,hr⟩ := singular_metric_limit hT hb Ω hχ hu hn h1 hreg hε hbar hw U (fun _ hy ↦ hy)
  exact hr x hp hx

end KAWA
