module

public import LeanGeometry.KahlerRicciFlow.TimePrimitive
public import ScalarNormBasic

/-!
# Scalar estimates on a compact time interval

Every spatial derivative of a jointly smooth family is continuous on
the product of a closed subinterval and a compact subchart. This gives
a bound in the fixed background norm of KAWA §2.3 up to both endpoints.
-/

public section
noncomputable section
namespace KAWA
open Set
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 1024

/-- The order k bound for any compact initial time interval strictly
inside the lifespan of a smooth scalar family. -/
theorem scalarCKNorm_compact (hb : IsKahler b) {φ : ℝ → FunR} {T S : ℝ} (ht : T < S)
    (hf : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) S) (k : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 T, scalarCKNorm b (φ t) k ≤ C := by
  let P := fun f : FunR ↦ ∃ t ∈ Icc 0 T, f = φ t
  have hP : ∀ (e : Chart n X) {K : Set V}, IsCompact K → K ⊆ e.val.target →
      ∀ j : ℕ, ∃ C : ℝ, ∀ f : FunR, P f → ∀ z ∈ K,
        ‖iteratedFDeriv ℝ j (f ∘ e.val.symm) z‖ ≤ C := by
    intro e K hk hs j
    have hi : Icc (0 : ℝ) T ⊆ Ico (0 : ℝ) S := fun _ h ↦ ⟨h.1,h.2.trans_lt ht⟩
    have hcont := ((hf e).continuousOn_iteratedFDeriv e.val.open_target j).mono (prod_mono hi hs)
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod hk).exists_bound_of_continuousOn hcont
    refine ⟨C,?_⟩
    rintro _ ⟨t,h,rfl⟩ z hz
    exact hC (t,z) ⟨h,hz⟩
  obtain ⟨C,hC⟩ := scalarCKNorm_bound hb k P hP
  exact ⟨C,fun t h ↦ hC _ ⟨t,h,rfl⟩⟩

end KAWA
