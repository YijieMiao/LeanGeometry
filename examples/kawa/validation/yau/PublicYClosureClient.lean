module

import KAWAYau

import Mathlib.Util.AssertNoSorry

/-! Closure check and the limiting equation at the compatible endpoint. -/

open KAWA KAWA.Yau MeasureTheory DifferentialGeometry Filter Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

assert_no_sorry KAWA.Yau.path_matrix_equivalence
assert_no_sorry KAWA.Yau.normalized_path_closure

variable [NeZero n] [ConnectedSpace X]
  {ι : Type*} {l : Filter ι} [l.NeBot] {σ κ : ι → ℝ} {s : ℝ}

example (hp : IsKahler p) (F : FunR) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℝ, 0 < k → ∀ (u : FunR) (q : ↥(closedForms n X)),
      IsKahler q → q = p + ddC n X u →
      (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        C⁻¹ • metricMatrix p e z ≤ metricMatrix q e z ∧
          metricMatrix q e z ≤ C • metricMatrix p e z :=
  path_matrix_equivalence hp F

example (hp : IsKahler p) (F : FunR) (x₀ : X) {v : ι → FunR} {u : FunR}
    (hs : Tendsto σ l (𝓝 s)) (hv : ∀ x : X, Tendsto (fun i ↦ v i x) l (𝓝 (u x)))
    (hbase : ∀ᶠ i in l, v i x₀ = 0)
    (hd : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Tendsto (fun i ↦ metricMatrix (ddC n X (v i)) e z) l (𝓝 (metricMatrix (ddC n X u) e z)))
    (hI : ∀ᶠ i in l, σ i ∈ Icc (0:ℝ) 1)
    (hq : ∀ᶠ i in l, IsKahler (p + ddC n X (v i)))
    (hk : ∀ᶠ i in l, 0 < κ i)
    (he : ∀ᶠ i in l, ∀ x,
      relativeDet hp (p + ddC n X (v i)) x = κ i * Real.exp (σ i * F x)) :
    ∃ k : ℝ, Tendsto κ l (𝓝 k) ∧ u x₀ = 0 ∧
      (∃ C : ℝ, 0 < C ∧ ∀ (e : Chart n X) z, z ∈ e.val.target →
        C⁻¹ • metricMatrix p e z ≤ metricMatrix (p + ddC n X u) e z ∧
          metricMatrix (p + ddC n X u) e z ≤ C • metricMatrix p e z) ∧
      IsKahler (p + ddC n X u) ∧ 0 < k ∧
      ∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (s * F x) :=
  normalized_path_closure hp F x₀ hs hv hbase hd hI hq hk he

example (hp : IsKahler p) (F : FunR) (x₀ : X)
    (hF : (∫ x, (Real.exp (F x) - 1) ∂μ(hp)) = 0)
    {v : ι → FunR} {u : FunR}
    (hs : Tendsto σ l (𝓝 1)) (hv : ∀ x : X, Tendsto (fun i ↦ v i x) l (𝓝 (u x)))
    (hbase : ∀ᶠ i in l, v i x₀ = 0)
    (hd : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Tendsto (fun i ↦ metricMatrix (ddC n X (v i)) e z) l (𝓝 (metricMatrix (ddC n X u) e z)))
    (hI : ∀ᶠ i in l, σ i ∈ Icc (0:ℝ) 1)
    (hq : ∀ᶠ i in l, IsKahler (p + ddC n X (v i)))
    (hk : ∀ᶠ i in l, 0 < κ i)
    (he : ∀ᶠ i in l, ∀ x,
      relativeDet hp (p + ddC n X (v i)) x = κ i * Real.exp (σ i * F x)) :
    Tendsto κ l (𝓝 1) ∧ u x₀ = 0 ∧ IsKahler (p + ddC n X u) ∧
      ∀ x, relativeDet hp (p + ddC n X u) x = Real.exp (F x) := by
  obtain ⟨k,hk',hu,_,hlim,_,hdet⟩ :=
    normalized_path_closure hp F x₀ hs hv hbase hd hI hq hk he
  have hc : classOf n X (p + ddC n X u) = classOf n X p :=
    (class_eq_iff n X _ _).mpr ⟨u,rfl⟩
  have hm := density_mass hp hc
  have hf := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp)
    F.contMDiff.continuous.rexp
  have hi := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp)
    (continuous_const (y := (1 : ℝ)))
  rw [integral_sub hf hi,sub_eq_zero] at hF
  simp_rw [hdet, one_mul, integral_const_mul, self_density, hF] at hm
  have hp1 : 0 < ∫ _ : X, (1 : ℝ) ∂μ(hp) := mass_positive hp continuous_const (fun _ ↦ zero_lt_one)
  have hk1 : k = 1 := mul_right_cancel₀ hp1.ne' (hm.trans (one_mul _).symm)
  subst k
  exact ⟨hk',hu,hlim,fun x ↦ by rw [hdet,one_mul,one_mul]⟩
