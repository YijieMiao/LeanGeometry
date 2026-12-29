module

public import ELog
public import EResidual

/-! # Regular iterates and regular data in the normalized logarithmic equation -/

public section
noncomputable section
namespace KAWA.Elliptic
open Filter Set LeanGeometry
open scoped Topology Manifold ContDiff NNReal Matrix.Norms.Elementwise
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 480000
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "G" => (chartForcing s e K a)
local notation "D" => (potentialDomain s e K U a)
local notation "P" => ChartPoints s K
local notation "π" => (chartPoint (s := s) (K := K) e)
local notation "T" => (potentialTime (s := s) (e := e) (K := K) (U := U) (α := a))
local notation "τ" => (Subtype.mk 1 (right_mem_Icc.mpr zero_le_one) : ↥J)
open scoped ComplexOrder
open KAWA.Mass
variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- The terminal value, without a prescribed time extension. -/
@[expose] def smoothEnd (w : ↥D × ℝ) : Prop :=
  ∃ u : FunR, ∀ x, w.1.val.1 (x,τ) = u x

/-- Smooth and independent of time, with a single representative on X. -/
@[expose] def fixedData (g : ↥G) : Prop :=
  ∃ f : FunR, ∀ x t, g.val.1 (x,t) = f x

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X] in
theorem smoothEnd_zero : smoothEnd (0 : ↥D × ℝ) :=
  ⟨0,fun _ ↦ rfl⟩

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X] in
theorem smoothEnd_add {v w : ↥D × ℝ} (hv : smoothEnd v) (hw : smoothEnd w) :
    smoothEnd (v+w) := by
  refine hv.elim fun u hu ↦ hw.elim fun f hf ↦ ⟨u+f,fun x ↦ ?_⟩
  exact congrArg₂ (· + ·) (hu x) (hf x)

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X] in
theorem fixedData_sub {v w : ↥G} (hv : fixedData v) (hw : fixedData w) :
    fixedData (v-w) := by
  refine hv.elim fun u hu ↦ hw.elim fun f hf ↦ ⟨u-f,fun x t ↦ ?_⟩
  exact congrArg₂ (· - ·) (hu x t) (hf x t)

/-- At a regular iterate the actual nonlinear terminal residual is
smooth on the manifold. This uses positivity on the whole finite cover. -/
theorem maps_regular (hp : IsKahler p)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (F : ↥D → ↥G) (H : (↥D × ℝ) → ↥G)
    (hH : ∀ w x t, (H w).val.1 (x,t) = (T w.1 - F w.1).val.1 (x,τ) + w.2)
    (hf : (∀ᶠ v in 𝓝 (0 : ↥D), ∀ i : ↥s, ∀ z ∈ K i,
        let A := metricMatrix p (e i) z
        let M := A + chartLevi (fun x ↦ v.val.1 (x,τ)) (e i) z
        M.PosDef ∧ (T v - F v).val.1 ((e i).val.symm z,τ) = Real.log (M.det.re/A.det.re))) :
    ∀ᶠ w in 𝓝 (0 : ↥D × ℝ), smoothEnd w → fixedData (H w) := by
  have ht : Tendsto (fun w : ↥D × ℝ ↦ w.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  filter_upwards [ht.eventually hf] with w hw h
  refine h.elim fun u hu ↦ ?_
  have he : (fun x ↦ w.1.val.1 (x,τ)) = ⇑u := funext hu
  have hlog := log_slice_smooth hp hK hc u (T w.1 - F w.1) (by
    rw [← he]; exact hw)
  refine hlog.2.elim fun f hh ↦ ⟨f + w.2 • (1 : FunR),fun x t ↦ ?_⟩
  exact (hH w x t).trans (congrArg₂ (· + ·) (hh.1 x) (mul_one w.2).symm)

end KAWA.Elliptic
