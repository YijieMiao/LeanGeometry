module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # The smooth slice and recovery of its density -/

section
noncomputable section
namespace KAWA.Elliptic
open Filter Set LeanGeometry
open scoped Topology Manifold ContDiff NNReal Matrix.Norms.Elementwise ComplexOrder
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

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

example (hp : IsKahler p)
  (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
  (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
  (u : FunR) (g : ↥G)
  (h : ∀ i : ↥s, ∀ z ∈ K i,
    (metricMatrix p (e i) z + chartLevi u (e i) z).PosDef ∧
    g.val.1 ((e i).val.symm z, τ) =
      Real.log ((metricMatrix p (e i) z + chartLevi u (e i) z).det.re /
        (metricMatrix p (e i) z).det.re)) : IsKahler (p + ddC n X u) ∧ ∃ f : FunR, (∀ x, g.val.1 (x, τ) = f x) ∧
    ∀ x, f x = Real.log (relativeDet hp (p + ddC n X u) x) :=
  log_slice_smooth hp hK hc u g h

example (hp : IsKahler p)
  (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
  (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
  (u : FunR) (g : ↥G)
  (h : ∀ i : ↥s, ∀ z ∈ K i,
    (metricMatrix p (e i) z + chartLevi u (e i) z).PosDef ∧
    g.val.1 ((e i).val.symm z, τ) =
      Real.log ((metricMatrix p (e i) z + chartLevi u (e i) z).det.re /
        (metricMatrix p (e i) z).det.re)) : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (fun x ↦ g.val.1 (x, τ)) ∧
    ∀ x, Real.exp (g.val.1 (x, τ)) = relativeDet hp (p + ddC n X u) x := by
  obtain ⟨hq, f, he, hr⟩ := log_slice_smooth hp hK hc u g h
  constructor
  · exact (funext he).symm ▸ f.contMDiff
  · intro x
    rw [he, hr, Real.exp_log (Mass.det_pos hp hq x)]

assert_no_sorry KAWA.Elliptic.log_slice_smooth
#print axioms KAWA.Elliptic.log_slice_smooth

end KAWA.Elliptic
