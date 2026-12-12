module

public import LeanWorkspace.KAWA.FlowUniqueness
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Abel

/-! # KAWA §3.4, Lemma 3.7. Uniform bounds on scalar potentials -/

public section
namespace KAWA
open Set Filter Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Elementwise
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
variable [IsManifold 𝓘(ℂ, V(n)) ω X]
variable [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯
variable {T : ℝ} {w : ℝ → ↥(closedForms n X)} {w₀ χ : ↥(closedForms n X)}

omit [IsManifold 𝓘(ℂ, V(n)) ω X] [CompactSpace X] [T2Space X] in
theorem smoothMetricFamily_affine (w₀ χ : ↥(closedForms n X)) (T : ℝ) :
    SmoothMetricFamily (fun t ↦ w₀ + t • χ) T := by
  intro e t z _ hz
  refine ⟨fun p ↦ metricMatrix w₀ e p.2 + p.1 • metricMatrix χ e p.2,
    ((metricMatrix_smooth w₀ e hz).comp (t,z) contDiffAt_snd).add
      (contDiffAt_fst.smul ((metricMatrix_smooth χ e hz).comp (t,z) contDiffAt_snd)), ?_⟩
  exact Eventually.of_forall fun p ↦ by simp only [metricMatrix_add, metricMatrix_smul]

theorem kahlerLog_le_at_max {a : ↥(closedForms n X)} {φ : FunR}
    (_ha : IsKahler a) (hp : IsKahler (a + ddC n X φ)) (Ω : PositiveVolume n X)
    {x : X} (hx : ∀ y, φ y ≤ φ x) :
    kahlerLog (a + ddC n X φ) Ω x ≤ kahlerLog a Ω x := by
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  have hz : e.val x ∈ e.val.target := e.val.map_source (mem_chart_source _ _)
  have hmax : IsLocalMax (⇑φ) x := Eventually.of_forall hx
  have hm : metricMatrix (ddC n X φ) e (e.val x) ≤ 0 := by
    rw [metricMatrix_ddC φ e hz]
    exact (smooth_maximum φ.contMDiff hmax).1
  have hle : metricMatrix (a + ddC n X φ) e (e.val x) ≤ metricMatrix a e (e.val x) := by
    rw [metricMatrix_add]
    exact add_le_of_nonpos_right hm
  have hd := det_le_det_of_posDef (metricMatrix_posDef hp e hz) hle
  have hd' := (Complex.le_def.mp hd).1
  have hΩ := Ω.positive e _ hz
  exact Real.log_le_log (div_pos (mul_pos (factorial_pos_real n)
    (metricMatrix_det_pos hp e hz)) hΩ)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd' (factorial_pos_real n).le) hΩ.le)

omit [IsManifold 𝓘(ℂ, V(n)) ω X] [ChartedSpace V(n) X] [T2Space X] in
theorem parabolic_linear_bound {f : X × ℝ → ℝ} {A : ℝ}
    (hc : ContinuousOn f (univ ×ˢ Ico 0 T)) (h₀ : ∀ x, f (x,0) = 0)
    (hd : ∀ t ∈ Ioo 0 T, ∀ x, (∀ y, f (y,t) ≤ f (x,t)) →
      ∃ d : ℝ, HasDerivWithinAt (fun s ↦ f (x,s)) d (Iio t) t ∧ d ≤ A)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : X) : f (x,t) ≤ A * t := by
  have hsub : Icc 0 t ⊆ Ico 0 T := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have h := (hc.mono (prod_mono_right hsub)).sub
    ((continuous_const (y := A)).mul continuous_snd).continuousOn
  apply sub_nonpos.mp
  refine parabolic_maximum (f := fun p ↦ f p - A * p.2) h (fun y ↦ by simp [h₀]) ?_
    x (show t ∈ Icc 0 t from ⟨ht.1, le_rfl⟩)
  intro u hu z hm
  obtain ⟨d, hder, hle⟩ := hd u ⟨hu.1, hu.2.trans_lt ht.2⟩ z
    (fun y ↦ (sub_le_sub_iff_right (A * u)).mp (hm y))
  exact ⟨d - A * 1, hder.fun_sub ((hasDerivWithinAt_id u (Iio u)).const_mul A),
    by rw [mul_one]; exact sub_nonpos.mpr hle⟩

/-- The bound is selected before the solution. The fixed background stays
positive past T, as in the strict time gap of §3.4. -/
theorem potential_bound {S : ℝ} (hT : 0 < T) (hTS : T < S)
    (hB : ∀ t ∈ Ico 0 S, IsKahler (w₀ + t • χ)) (Ω : PositiveVolume n X) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : ℝ → FunR,
      ContinuousOn (fun p : X × ℝ ↦ φ p.2 p.1) (univ ×ˢ Ico 0 T) →
      φ 0 = 0 → (∀ t ∈ Ioo 0 T, IsKahler (w₀ + t • χ + ddC n X (φ t))) →
      (∀ t ∈ Ioo 0 T, ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
        (kahlerLog (w₀ + t • χ + ddC n X (φ t)) Ω x) (Iio t) t) →
      ∀ t ∈ Ico 0 T, ∀ x : X, |φ t x| ≤ C := by
  have hc := (smoothMetricFamily_affine w₀ χ S).continuousOn_kahlerLog hB Ω
  have hsub : Icc 0 T ⊆ Ico 0 S := fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hTS⟩
  obtain ⟨M, hM⟩ := (isCompact_univ.prod isCompact_Icc).exists_bound_of_continuousOn
    (hc.mono (prod_mono_right hsub))
  let A := max M 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hm (t : ℝ) (ht : t ∈ Ioo 0 T) (x : X) : |kahlerLog (w₀ + t • χ) Ω x| ≤ A := by
    rw [← Real.norm_eq_abs]
    exact (hM (x,t) ⟨mem_univ _, ht.1.le, ht.2.le⟩).trans (le_max_left _ _)
  refine ⟨A * T, mul_pos hA hT, ?_⟩
  intro φ hφ hi hp hd t ht x
  have hi' (y : X) : φ 0 y = 0 := by rw [hi]; rfl
  have hK (u : ℝ) (hu : u ∈ Ioo 0 T) := hB u (hsub ⟨hu.1.le, hu.2.le⟩)
  apply le_trans _ (mul_le_mul_of_nonneg_left ht.2.le hA.le)
  apply abs_le.mpr
  constructor
  · apply neg_le.mp
    refine parabolic_linear_bound (f := fun p ↦ -φ p.2 p.1) hφ.neg
      (fun y ↦ neg_eq_zero.mpr (hi' y)) ?_ ht x
    intro u hu y hy
    have he : w₀ + u • χ + ddC n X (φ u) + ddC n X (-φ u) = w₀ + u • χ := by
      rw [map_neg]; abel
    have h := kahlerLog_le_at_max (φ := -φ u) (hp u hu) (by rw [he]; exact hK u hu) Ω
      (x := y) hy
    rw [he] at h
    exact ⟨_, (hd u hu y).neg, (neg_le_neg h).trans (neg_le.mp (abs_le.mp (hm u hu y)).1)⟩
  · refine parabolic_linear_bound (f := fun p ↦ φ p.2 p.1) hφ hi' ?_ ht x
    intro u hu y hy
    exact ⟨_, hd u hu y,
      (kahlerLog_le_at_max (hK u hu) (hp u hu) Ω hy).trans (abs_le.mp (hm u hu y)).2⟩

end KAWA
