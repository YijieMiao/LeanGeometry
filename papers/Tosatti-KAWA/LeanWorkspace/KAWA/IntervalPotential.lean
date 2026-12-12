module

public import LeanWorkspace.KAWA.FlowInterval

/-! # KAWA Lemma 3.3 on the intrinsic half-open time domain -/

public section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
variable [IsManifold 𝓘(ℂ, V(n)) ω X]
variable [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯
variable {T : ℝ} {w : ℝ → ↥(closedForms n X)} {w₀ χ : ↥(closedForms n X)}


/-- The metric family admits a representative smooth on the cylinder only. -/
@[expose] def SmoothIntervalMetric (g : Ico 0 T → KahlerMetric n X) : Prop :=
  ∃ v : ℝ → ↥(closedForms n X), SmoothMetricFamily v T ∧
    ∀ t : Ico 0 T, v t.val = (g t).val

/-- The scalar family is smooth up to time zero in local coordinates. -/
@[expose] def SmoothIntervalPotential (φ : Ico 0 T → FunR) : Prop :=
  ∃ F : ℝ → FunR, SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ F p.2 p.1) T ∧
    ∀ t : Ico 0 T, F t.val = φ t

/-- Both unknowns are defined only on the time domain in the notes.
The within derivative is the same for every real-valued representative. -/
theorem solvesKRF_iff_interval_potential (hT : 0 < T) (g₀ : KahlerMetric n X)
    (g : Ico 0 T → KahlerMetric n X) (hg : SmoothIntervalMetric g)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) :
    SolvesKRF hT g₀ g ↔
      ∃ φ : Ico 0 T → FunR, SmoothIntervalPotential φ ∧ φ ⟨0, le_rfl, hT⟩ = 0 ∧
        ∀ t : Ico 0 T,
          (g t).val = g₀.val + t.val • χ + ddC n X (φ t) ∧
          IsKahler (g₀.val + t.val • χ + ddC n X (φ t)) ∧
          ∀ (x : X) (q : ℝ → ℝ), (∀ s : Ico 0 T, q s.val = φ s x) →
            HasDerivWithinAt q ((g t).kahlerLog Ω x) (Ico 0 T) t.val := by
  obtain ⟨v, hs, hv⟩ := hg
  have hp : ∀ s ∈ Ico 0 T, IsKahler (v s) := by
    intro s h
    rw [hv ⟨s,h⟩]
    exact (g ⟨s,h⟩).property
  have he := solvesKRF_iff (w := v) hT g₀ g (fun t ht ↦ hv ⟨t,ht⟩)
  rw [he, kahlerRicciFlow_iff_potential hs hp Ω hχ hT]
  constructor
  · rintro ⟨F, hF, h0, hd⟩
    refine ⟨fun t ↦ F t.val, ⟨F, hF, fun _ ↦ rfl⟩, h0, ?_⟩
    intro t
    obtain ⟨heq, hK, h⟩ := hd t.val t.property
    refine ⟨(hv t).symm.trans heq, hK, ?_⟩
    intro x q hq
    rw [KahlerMetric.kahlerLog_eq, ← hv t, heq]
    exact (h x).congr (fun s hs' ↦ hq ⟨s,hs'⟩) (hq t)
  · rintro ⟨φ, ⟨F,hF,hφ⟩, h0, hd⟩
    refine ⟨F, hF, (hφ ⟨0, le_rfl, hT⟩).trans h0, ?_⟩
    intro s hs'
    let t : Ico (0 : ℝ) T := ⟨s,hs'⟩
    obtain ⟨heq, hK, h⟩ := hd t
    have het : F s = φ t := hφ t
    rw [het]
    refine ⟨(hv t).trans heq, hK, ?_⟩
    intro x
    have hq := h x (fun r ↦ F r x) (fun r ↦ congrArg (fun f : FunR ↦ f x) (hφ r))
    rw [KahlerMetric.kahlerLog_eq, heq] at hq
    exact hq

end KAWA
