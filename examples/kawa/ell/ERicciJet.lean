module

public import YPath
public import LeanGeometry.Geometry.Kahler.ChernBianchi

/-!
# Uniform spatial bounds for Ricci and its first derivative along the Calabi path

The scalar multiplier contributes a spatial constant to the logarithmic
volume ratio. The resulting Ricci matrix is affine in the parameter.
-/

public section
noncomputable section
namespace KAWA.Elliptic
open KAWA.Yau Set Complex
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1700000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => (Fin n → ℂ)
local notation "J" => Icc (0 : ℝ) 1
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

private theorem continuous_wirtinger_affine (A B : V → Mat) {K : Set V}
    (hA : ∀ z ∈ K, ContDiffAt ℝ ∞ A z) (hB : ∀ z ∈ K, ContDiffAt ℝ ∞ B z) :
    ContinuousOn (fun p : ℝ × V ↦ fun i : Fin n ↦
      wirtinger (A + (-p.1) • B) p.2 (Pi.single i 1)) (J ×ˢ K) := by
  have hd : ContinuousOn (fun p : ℝ × V ↦ fderiv ℝ (A + (-p.1) • B) p.2) (J ×ˢ K) := by
    have hc : ContinuousOn
        (fun p : ℝ × V ↦ fderiv ℝ A p.2 + (-p.1) • fderiv ℝ B p.2) (J ×ˢ K) := by
      intro p hp
      have ha := ((hA _ hp.2).fderiv_right (m := ∞) (by simp)).continuousAt
      have hb := ((hB _ hp.2).fderiv_right (m := ∞) (by simp)).continuousAt
      exact ((ha.comp continuousAt_snd).add
        (continuousAt_fst.neg.smul (hb.comp continuousAt_snd))).continuousWithinAt
    apply hc.congr
    intro p hp
    exact (((hA _ hp.2).differentiableAt (by simp)).hasFDerivAt.add
      (((hB _ hp.2).differentiableAt (by simp)).hasFDerivAt.const_smul (-p.1))).fderiv
  apply continuousOn_pi.mpr
  intro i
  let v : V := Pi.single i 1
  exact ((hd.clm_apply (continuousOn_const (c := v))).sub
    ((hd.clm_apply (continuousOn_const (c := I • v))).const_smul I)).const_smul
      (2 : ℂ)⁻¹

/-- A common compact subchart bound chosen before the path parameter,
multiplier and solution metric. No comparison hypothesis is required. -/
theorem ricci_jet_bound (hp : IsKahler p) (F : FunR) (e : Chart n X)
    {K : Set V} (hK : IsCompact K) (hs : K ⊆ e.val.target) :
    ∃ B : ℝ, 0 < B ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ (k : ℝ), 0 < k →
      ∀ (q : ↥(closedForms n X)) (hq : IsKahler q),
        (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) → ∀ z ∈ K,
        let R := metricMatrix (ricciForm q hq) e
        ‖R z‖ ≤ B ∧ ‖fun i : Fin n ↦ wirtinger R z (Pi.single i 1)‖ ≤ B ∧
          ‖fun i : Fin n ↦ chernSymbol p e z i‖ ≤ B := by
  let A := metricMatrix (ricciForm p hp) e
  let B := metricMatrix (ddC n X F) e
  have hA (z) (hz : z ∈ K) : ContDiffAt ℝ ∞ A z := metricMatrix_smooth _ e (hs hz)
  have hB (z) (hz : z ∈ K) : ContDiffAt ℝ ∞ B z := metricMatrix_smooth _ e (hs hz)
  have hc : IsCompact (J ×ˢ K) := isCompact_Icc.prod hK
  have hm : ContinuousOn (fun r : ℝ × V ↦ (A + (-r.1) • B) r.2) (J ×ˢ K) := by
    intro r hr
    exact (((hA _ hr.2).continuousAt.comp continuousAt_snd).add
      (continuousAt_fst.neg.smul ((hB _ hr.2).continuousAt.comp continuousAt_snd))).continuousWithinAt
  have hΓ : ContinuousOn (fun z ↦ fun i : Fin n ↦ chernSymbol p e z i) K :=
    continuousOn_pi.mpr fun i z hz ↦ (chernSymbol_smooth hp e (hs hz) i).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hm
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn (continuous_wirtinger_affine A B hA hB)
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn hΓ
  let M := max (max 1 C) (max D L)
  have hm₁ : max 1 C ≤ M := le_max_left _ _
  have hm₂ : max D L ≤ M := le_max_right _ _
  refine ⟨M,zero_lt_one.trans_le ((le_max_left _ _).trans hm₁),?_⟩
  intro s ht k hk q hq he z hz R
  have hR : R = A + (-s) • B := by
    funext y
    unfold R
    rw [ricci_path hp hq F hk he, sub_eq_add_neg, ← neg_smul, metricMatrix_add, metricMatrix_smul]
    rfl
  rw [hR]
  exact ⟨(hC (s,z) ⟨ht,hz⟩).trans ((le_max_right _ _).trans hm₁),
    (hD (s,z) ⟨ht,hz⟩).trans ((le_max_left _ _).trans hm₂),
    (hL z hz).trans ((le_max_right _ _).trans hm₂)⟩

end KAWA.Elliptic
