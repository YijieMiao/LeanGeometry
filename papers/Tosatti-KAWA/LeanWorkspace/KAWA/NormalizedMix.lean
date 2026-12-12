module

public import LeanWorkspace.KAWA.NormalizedLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A mixed barrier comparison for initial-metric independence in KAWA §5

For fixed δ, openness absorbs the exponentially decaying error in the two
reference forms. The constant in the log-volume comparison comes from (5.6)
and is independent of δ. Only the late starting time depends on δ.
-/

public section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology ComplexOrder MatrixOrder

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
variable [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯
variable {w₀ b₀ χ : ↥(closedForms n X)} {w b : ℝ → ↥(closedForms n X)}
  {u : X → ℝ} {ε δ t : ℝ}

private theorem mix_levi_sub {f g : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    leviMatrix (fderiv ℝ (fderiv ℝ (f - g)) z) =
      leviMatrix (fderiv ℝ (fderiv ℝ f) z) - leviMatrix (fderiv ℝ (fderiv ℝ g) z) := by
  have he : fderiv ℝ (f - g) =ᶠ[𝓝 z] fderiv ℝ f - fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y h₁ h₂
    exact fderiv_sub (h₁.differentiableAt two_ne_zero) (h₂.differentiableAt two_ne_zero)
  rw [he.fderiv_eq, fderiv_sub
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one]
  refine Matrix.ext fun i j ↦ ?_
  apply Complex.ext <;>
    simp only [leviMatrix, Matrix.of_apply, Matrix.sub_apply, leviValue,
      Complex.sub_re, Complex.sub_im, _root_.sub_apply] <;> ring

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem mix_chart_C2 {f : X → ℝ} {x : X}
    (hf : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ f x) :
    ContDiffAt ℝ 2 (f ∘ (chartAt (Fin n → ℂ) x).symm) (chartAt (Fin n → ℂ) x x) := by
  have h := contMDiffAt_iff_source.mp (hf.of_le (m := 2) (by simp))
  rw [ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt] at h
  exact h

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem mix_levi_min {x : X} {f g : X → ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ g x)
    (hm : IsLocalMin (fun y ↦ f y - g y) x) :
    let e := chartAt (Fin n → ℂ) x
    leviMatrix (fderiv ℝ (fderiv ℝ (g ∘ e.symm)) (e x)) ≤
      leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e x)) := by
  have hm' : IsLocalMax (fun y ↦ g y - f y) x := by
    simpa only [neg_sub] using hm.neg
  have h := chartHessian_nonpos (mix_chart_C2 (hg.sub hf)) hm'
  apply sub_nonpos.mp
  rw [← mix_levi_sub (mix_chart_C2 hg) (mix_chart_C2 hf)]
  exact h

private theorem mix_log_bound {a d : ↥(closedForms n X)} {φ ξ : FunR}
    (Ω : PositiveVolume n X) (hu : Continuous u)
    (hδ : 0 < δ) (hδ' : δ < 1)
    (hp : IsKahler ((δ * ε) • b₀ + Real.exp (-t) •
      (w₀ + (-(1-δ)) • b₀ + (-δ) • χ)))
    (ha : a = Real.exp (-t) • w₀ + (1-Real.exp (-t)) • χ + ddC n X φ)
    (hd : d = Real.exp (-t) • b₀ + (1-Real.exp (-t)) • χ + ddC n X ξ)
    (hk : IsKahler d)
    (x : X) (hx : 0 < u x)
    (hreg : ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ u) x)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → 0 < u (e.val.symm z) →
      ε • metricMatrix b₀ e z ≤ metricMatrix χ e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ u) ∘ e.val.symm)) z))
    (hm : ∀ y : X, 0 < u y → (1-δ) * ξ y + δ * Real.log (u y) - φ y ≤
      (1-δ) * ξ x + δ * Real.log (u x) - φ x) :
    kahlerLog d Ω x + n * Real.log (1-δ) ≤ kahlerLog a Ω x := by
  let F := δ⁻¹ • (φ - (1-δ) • ξ)
  have hF (y : X) : δ * F y = φ y - (1-δ) * ξ y := by
    change δ * (δ⁻¹ * (φ y - (1-δ) * ξ y)) = _
    rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
  have hmin : IsLocalMin (fun y ↦ F y - (Real.log ∘ u) y) x := by
    filter_upwards [hu.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    change F x - Real.log (u x) ≤ F y - Real.log (u y)
    apply (mul_le_mul_iff_right₀ hδ).mp
    rw [mul_sub, mul_sub, hF, hF]
    linarith only [hm y hy]
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  have he : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source he
  have hB : ε • metricMatrix b₀ e (e.val x) ≤
      metricMatrix χ e (e.val x) + metricMatrix (ddC n X F) e (e.val x) := by
    rw [metricMatrix_ddC F e hz]
    exact (hbar e _ hz (by rwa [e.val.left_inv he])).trans
      (add_le_add_right (mix_levi_min (F.contMDiff x) hreg hmin) _)
  have hφ : φ = δ • F + (1-δ) • ξ := by
    unfold F
    rw [smul_inv_smul₀ hδ.ne', sub_add_cancel]
  have horder : metricMatrix ((1-δ) • d) e (e.val x) ≤ metricMatrix a e (e.val x) := by
    have h₁ := (metricMatrix_posDef hp e hz).posSemidef.nonneg
    have h₂ := sub_nonneg.mpr (smul_le_smul_of_nonneg_left hB hδ.le)
    clear_value F
    rw [ha, hd, hφ, map_add, map_smul, map_smul, ← sub_nonneg]
    simp only [metricMatrix_add, metricMatrix_smul] at h₁ ⊢
    convert add_nonneg h₁ h₂ using 1
    module
  have hpos := hk.smul (sub_pos.mpr hδ')
  rw [← kahlerLog_smul hk (sub_pos.mpr hδ') Ω]
  have hdet := det_le_det_of_posDef (metricMatrix_posDef hpos e hz) horder
  have hΩ := Ω.positive e _ hz
  exact Real.log_le_log (div_pos (mul_pos (factorial_pos_real n)
    (metricMatrix_det_pos hpos e hz)) hΩ)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Complex.le_def.mp hdet).1 (factorial_pos_real n).le) hΩ.le)

/-- The normalized mixed potential comparison on the complement of the poles.
There is no order assumption on the two initial metrics. -/
theorem normalized_mix_at_max {φ ξ : ℝ → FunR}
    (h₀ : IsKahler b₀) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (hu : Continuous u) (hn : ∀ x, 0 ≤ u x)
    (hb : ∀ x, u x ≤ 1)
    (hreg : ∀ x, 0 < u x → ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ u) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → 0 < u (e.val.symm z) →
      ε • metricMatrix b₀ e z ≤ metricMatrix χ e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ u) ∘ e.val.symm)) z))
    (_hi : φ 0 = 0)
    (H : ∀ T : ℝ, 0 < T →
      SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
      ∀ t ∈ Ico 0 T,
        w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
        IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
          (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t)
    (hj : ξ 0 = 0)
    (G : ∀ T : ℝ, 0 < T →
      SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ξ p.2 p.1) T ∧
      ∀ t ∈ Ico 0 T,
        b t = Real.exp (-t) • b₀ + (1 - Real.exp (-t)) • χ + ddC n X (ξ t) ∧
        IsKahler (b t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ ξ s x)
          (kahlerLog (b t) Ω x - ξ t x) (Ico 0 T) t) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ S : ℝ, 0 ≤ S ∧
      ∀ t : ℝ, S ≤ t → ∀ x : X, 0 < u x →
        (∀ y : X, 0 < u y →
          (1-δ) * ξ t y + δ * Real.log (u y) - φ t y ≤
          (1-δ) * ξ t x + δ * Real.log (u x) - φ t x) →
        (1-δ) * kahlerLog (b t) Ω x + δ * Real.log (u x) - kahlerLog (w t) Ω x ≤
          C * δ - n * Real.log (1-δ) := by
  have hv : IsNormalizedFlow b₀ b := (normalized_iff_potential Ω hχ).mpr ⟨ξ, hj, G⟩
  obtain ⟨C,hC,h⟩ := normalized_weight_log_lower h₀ Ω hχ hu hn hb hreg hε hbar
  refine ⟨C,hC,?_⟩
  intro δ hδ
  let D := w₀ + (-(1-δ)) • b₀ + (-δ) • χ
  have hpos := Real.tendsto_exp_neg_atTop_nhds_zero.eventually
    (eventually_kahler_variation (h₀.smul (mul_pos hδ.1 hε)) D)
  obtain ⟨S,hS⟩ := eventually_atTop.1 hpos
  refine ⟨max S 0,le_max_right _ _,?_⟩
  intro t ht x hx hm
  have ht' := (le_max_right S 0).trans ht
  have hT : 0 < t + 1 := add_pos_of_nonneg_of_pos ht' one_pos
  have hmem : t ∈ Ico 0 (t+1) := ⟨ht', lt_add_one _⟩
  have ha := (H _ hT).2 t hmem
  have hd := (G _ hT).2 t hmem
  have hlog := mix_log_bound Ω hu hδ.1 hδ.2 (hS t ((le_max_left S 0).trans ht))
    ha.1 hd.1 hd.2.1 x hx (hreg x hx) hbar hm
  have hvol := mul_le_mul_of_nonneg_left (h b hv t ht' x hx) hδ.1.le
  linarith only [hlog,hvol]

end KAWA
