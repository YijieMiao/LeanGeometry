module

public import YLinear
public import SmoothResidual
import YTrace

/-! # From the terminal chart formula to a smooth logarithmic density

The covering charts give positivity at each point. Positivity transfers on
overlaps. The invariant global volume ratio then supplies a smooth function
that agrees with the terminal slice on the entire manifold.
-/

public section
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

private theorem positive_from_cover (q : ↥(closedForms n X))
    (hq : ∀ x : X, ∃ d : Chart n X,
      x ∈ d.val.source ∧ (metricMatrix q d (d.val x)).PosDef) :
    IsKahler q := by
  refine (isKahler_iff_sphere q).mpr ?_
  intro b z hz
  obtain ⟨d, hd, hpos⟩ := hq (b.val.symm z)
  have ht := d.val.map_source hd
  have h := (positive_iff_sphere _).mp
    ((positive_iff_posDef (metricMatrix_isHermitian q d ht) (metricMatrix_eval q d ht)).mpr hpos)
  have hb := (sphere_positive_iff_of_overlap q d b _ hd (b.val.map_target hz)).mp h
  rwa [b.val.right_inv hz] at hb

/-- A smooth potential satisfying the positive chartwise determinant formula
yields a Kähler metric. Its terminal log-density is a single smooth function. -/
theorem log_slice_smooth (hp : IsKahler p)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (u : FunR) (g : ↥G)
    (h : ∀ i : ↥s, ∀ z ∈ K i,
      (metricMatrix p (e i) z + chartLevi u (e i) z).PosDef ∧
      g.val.1 ((e i).val.symm z, τ) =
        Real.log ((metricMatrix p (e i) z + chartLevi u (e i) z).det.re /
          (metricMatrix p (e i) z).det.re)) :
    IsKahler (p + ddC n X u) ∧ ∃ f : FunR, (∀ x, g.val.1 (x, τ) = f x) ∧
      ∀ x, f x = Real.log (relativeDet hp (p + ddC n X u) x) := by
  have hloc (x : X) : ∃ d : Chart n X, x ∈ d.val.source ∧
      (metricMatrix (p + ddC n X u) d (d.val x)).PosDef ∧
      g.val.1 (x, τ) = Real.log (relativeDet hp (p + ddC n X u) x) := by
    obtain ⟨i, hi, hx, hz⟩ := hc x
    have hmem := interior_subset hz
    have ht := (hK i).2 hmem
    obtain ⟨hpos, he⟩ := h ⟨i, hi⟩ ((e i).val x) hmem
    refine ⟨e i, hx, ?_, ?_⟩
    · rw [metricMatrix_add, metricMatrix_ddC u _ ht]
      exact hpos
    · change g.val.1 ((e i).val.symm ((e i).val x), τ) = _ at he
      rw [(e i).val.left_inv hx] at he
      rw [relativeDet_chart hp _ (e i) hx, metricMatrix_add, metricMatrix_ddC u _ ht]
      exact he
  have hq := positive_from_cover (p + ddC n X u) fun x ↦ by
    obtain ⟨d, hx, hpos, _⟩ := hloc x
    exact ⟨d, hx, hpos⟩
  refine ⟨hq, volumeLogRatio (kahlerVolume _ hq) (kahlerVolume _ hp), ?_, Yau.log_ratio hp hq⟩
  intro x
  obtain ⟨_, _, _, he⟩ := hloc x
  exact he.trans (Yau.log_ratio hp hq x).symm

end KAWA.Elliptic
