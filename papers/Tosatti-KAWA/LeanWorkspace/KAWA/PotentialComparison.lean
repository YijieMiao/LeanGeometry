module

public import LeanWorkspace.KAWA.KahlerVolume
public import LeanWorkspace.KAWA.MetricTrace

/-!
# Uniqueness of the scalar Kähler–Ricci potentials in Theorem 3.4

The backgrounds may vary with time. Only the two perturbed forms are required
to be positive, and only at interior times. The one-sided derivatives suffice
for applying the maximum principle on each compact subinterval.
-/

public section
namespace KAWA

open Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]

local notation "V" => (Fin n → ℂ)
local notation "Smooth" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- Two smooth-in-space potentials satisfying the same scalar equation and
initial condition coincide on the entire half-open interval of definition. -/
theorem parabolic_potential_unique {T : ℝ}
    {φ ψ : ℝ → Smooth} {B : ℝ → ↥(closedForms n X)} (Ω : PositiveVolume n X)
    (hφ : ContinuousOn (fun p : X × ℝ ↦ φ p.2 p.1) (univ ×ˢ Ico 0 T))
    (hψ : ContinuousOn (fun p : X × ℝ ↦ ψ p.2 p.1) (univ ×ˢ Ico 0 T))
    (h₀ : φ 0 = ψ 0)
    (hA : ∀ t ∈ Ioo 0 T, IsKahler (B t + ddC n X (φ t)))
    (hB : ∀ t ∈ Ioo 0 T, IsKahler (B t + ddC n X (ψ t)))
    (hdφ : ∀ t ∈ Ioo 0 T, ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
      (kahlerLog (B t + ddC n X (φ t)) Ω x) (Iio t) t)
    (hdψ : ∀ t ∈ Ioo 0 T, ∀ x : X, HasDerivWithinAt (fun s ↦ ψ s x)
      (kahlerLog (B t + ddC n X (ψ t)) Ω x) (Iio t) t) :
    ∀ t ∈ Ico 0 T, φ t = ψ t := by
  let e : X → Chart n X := fun x ↦ ⟨chartAt V x, chart_mem_atlas _ _⟩
  let z (x : X) := (e x).val x
  have hz (x : X) : z x ∈ (e x).val.target :=
    (e x).val.map_source (show x ∈ (e x).val.source from mem_chart_source _ x)
  let H := fun p : X × ℝ ↦ metricMatrix (B p.2) (e p.1) (z p.1)
  let D := fun p : X × ℝ ↦ Ω.density (e p.1) (z p.1) / (n.factorial : ℝ)
  have hs (u : Smooth) (x : X) :
      ContDiffAt ℝ 2 (u ∘ (chartAt V x).symm) (chartAt V x x) :=
    (smooth_in_chart u (e x) (hz x)).of_le (by simp)
  have hmat (u : Smooth) (t : ℝ) (x : X) :
      H (x,t) + chartHessian (Fin n) u x (hs u x) =
        metricMatrix (B t + ddC n X u) (e x) (z x) := by
    rw [metricMatrix_add, metricMatrix_ddC u (e x) (hz x)]
    rfl
  have hlog (u : Smooth) (t : ℝ) (x : X) :
      Real.log ((H (x,t) + chartHessian (Fin n) u x (hs u x)).det.re / D (x,t)) =
        kahlerLog (B t + ddC n X u) Ω x := by
    rw [hmat]
    unfold D
    rw [div_div_eq_mul_div, mul_comm _ (n.factorial : ℝ)]
    rfl
  intro t ht
  refine ContMDiffMap.ext fun x ↦ ?_
  refine chart_log_det_unique (ι := Fin n) (H := H) (Ω := D)
    hφ hψ (fun x ↦ congrArg (fun u : Smooth ↦ u x) h₀)
    (fun _ _ x ↦ div_pos (Ω.positive _ _ (hz x)) (factorial_pos_real n))
    (fun t _ ↦ hs (φ t)) (fun t _ ↦ hs (ψ t)) ?_ ?_ ?_ ?_ x ht
  · intro s h y
    rw [hmat (φ s) s y]
    exact metricMatrix_posDef (hA s h) _ (hz y)
  · intro s h y
    rw [hmat (ψ s) s y]
    exact metricMatrix_posDef (hB s h) _ (hz y)
  · intro s h y
    rw [hlog (φ s) s y]
    exact hdφ s h y
  · intro s h y
    rw [hlog (ψ s) s y]
    exact hdψ s h y

end KAWA
