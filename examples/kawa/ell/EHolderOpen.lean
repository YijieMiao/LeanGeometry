module

public import EHolder

/-! # Nonlinear local solvability of the prescribed logarithmic volume equation -/

public section
noncomputable section
namespace KAWA.Elliptic
open Filter Set LeanGeometry
open scoped Topology Manifold ContDiff NNReal Matrix.Norms.Elementwise
set_option maxHeartbeats 4900000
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

/-- Near any smooth Kähler metric the normalized logarithmic equation
has genuine positive C² solutions with locally Hölder real Hessian along any smooth direction, on both
sides of zero. The potential is common to all holomorphic charts. -/
theorem local_log_holder [NeZero n] [ConnectedSpace X] (hp : IsKahler p) (f : FunR) :
    ∀ᶠ r : ℝ in 𝓝 0, ∃ (u : X → ℝ) (c : ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) ∧
      LocallyHolderHessian n (1/2) u ∧
      ∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix p j z + chartLevi u j z).PosDef ∧
        Real.log ((metricMatrix p j z + chartLevi u j z).det.re /
          (metricMatrix p j z).det.re) = r * f (j.val.symm z) - c := by
  refine (atlas_forcing n X).elim fun s h ↦ h.elim fun e h ↦ h.elim fun K h ↦
    h.elim fun U hu ↦ ?_
  let A : ℝ≥0 := 1/2
  have ha : 0 < (A:ℝ) := by norm_num [A]
  have hl : (A:ℝ) < 1 := by norm_num [A]
  refine (hu.2.2.2 _ ha hl f).elim fun g hg ↦ ?_

  have ht : Tendsto (fun r : ℝ ↦ r • g) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun r : ℝ ↦ r • g) := continuous_id.smul continuous_const
    simpa only [zero_smul] using h.tendsto (0 : ℝ)
  filter_upwards [ht.eventually (solve_near hp hu.1 hu.2.1 hu.2.2.1 ha hl)] with r hr
  obtain ⟨w,_,hw⟩ := hr ⟨r • f,fun x t ↦ congrArg (r * ·) (hg x t)⟩
  have hU := hu.1
  have hK := hu.2.1
  have hc := hu.2.2.1
  let u := fun x ↦ w.1.val.1 (x,τ)
  have h1 : (fun x ↦ potentialValue w.1 (x,1)) = u := by
    funext x
    unfold potentialValue
    dsimp only
    rw [projIcc_of_mem _ (right_mem_Icc.mpr zero_le_one)]
  have hs : ∀ j : Chart n X, ∀ z ∈ j.val.target,
      ContDiffAt ℝ 2 (u ∘ j.val.symm) z := by
    rw [← h1]
    exact potentialValue_contDiffAt hc (fun i ↦ (hU i).1) (fun i ↦ (hU i).2.1)
      w.1 1 (right_mem_Icc.mpr zero_le_one)
  refine ⟨u,w.2,hs,terminal_hessian A (by norm_num [A]) (by norm_num [A])
    (fun i ↦ (hU i).1) (fun i ↦ (hU i).2.1) hK hc w.1,positive_slices_global hp hK hc u (fun x ↦ r * f x - w.2) hs ?_⟩
  intro i z hz
  have h := hw i z hz
  refine ⟨h.1,h.2.trans ?_⟩
  exact congrArg (fun t ↦ r * t - w.2) (hg _ τ)

end KAWA.Elliptic
