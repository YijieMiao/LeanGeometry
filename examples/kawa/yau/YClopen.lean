module

public import MRealize
public import LeanGeometry.Geometry.Kahler.Disconnected
public import LeanGeometry.Analysis.Matrix.DeterminantOrder
public import Mathlib.Tactic.Linarith

/-! # Component normalization for the smooth complex Monge–Ampère equation -/

public section
noncomputable section
namespace KAWA.Yau
open KAWA.Mass
open MeasureTheory DifferentialGeometry Filter Set Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

/-- At a local maximum of the potential, the Monge–Ampère density can
only decrease. The reference measure is arbitrary. -/
theorem density_le_at_max (hp : IsKahler p) {b : ↥(closedForms n X)} (u : FunR)
    (hq : IsKahler (b + ddC n X u)) {x : X} (hx : IsLocalMax (⇑u) x) :
    relativeDet hp (b + ddC n X u) x ≤ relativeDet hp b x := by
  let e := achart V x
  have hx' : x ∈ e.val.source := mem_chart_source V x
  have hz := e.val.map_source hx'
  rw [relativeDet_chart hp _ e hx', relativeDet_chart hp b e hx']
  apply div_le_div_of_nonneg_right _ (metricMatrix_det_pos hp e hz).le
  apply (Complex.le_def.mp ?_).1
  apply det_le_det_of_posDef (metricMatrix_posDef hq e hz)
  rw [metricMatrix_add, metricMatrix_ddC u e hz]
  exact add_le_of_nonpos_right (smooth_maximum u.contMDiff hx).1

theorem self_density (hp : IsKahler p) (x : X) : relativeDet hp p x = 1 := by
  have hx : x ∈ (achart V x).val.source := mem_chart_source V x
  rw [relativeDet_chart hp p _ hx, div_self (metricMatrix_det_pos hp _ ((achart V x).val.map_source hx)).ne']

/-- A constant volume multiplier on any one nonempty clopen component
must be one for cohomologous Kähler metrics. -/
theorem multiplier_on_clopen (hp : IsKahler p) (hq : IsKahler q)
    (hc : classOf n X q = classOf n X p) {s : Set X} (hs : IsClopen s)
    (hne : s.Nonempty) {c : ℝ} (he : ∀ x ∈ s, relativeDet hp q x = c) : c = 1 := by
  obtain ⟨u, h⟩ := (class_eq_iff n X q p).mp hc
  obtain ⟨x,hx,hmax⟩ := hs.isClosed.isCompact.exists_isMaxOn hne u.contMDiff.continuous.continuousOn
  obtain ⟨y,hy,hmin⟩ := hs.isClosed.isCompact.exists_isMaxOn hne
    (-u).contMDiff.continuous.continuousOn
  have hu : q + ddC n X (-u) = p := by rw [h, map_neg, add_neg_cancel_right]
  apply le_antisymm
  · rw [← he x hx, ← self_density hp x, h]
    exact density_le_at_max hp u (h ▸ hq) (hmax.isLocalMax (hs.isOpen.mem_nhds hx))
  · have h' := density_le_at_max hp (b := q) (-u) (hu.symm ▸ hp)
      (hmin.isLocalMax (hs.isOpen.mem_nhds hy))
    rwa [hu, self_density hp, he y hy] at h'

/-- The single global scaling constant in the solver premise of
ratio_realization is impossible across a nontrivial clopen partition. -/
theorem incompatible_density (hp : IsKahler p) {s : Set X} (hs : IsClopen s)
    (h₁ : s.Nonempty) (h₂ : sᶜ.Nonempty) :
    ∃ ρ : FunR, (∀ x, 0 < ρ x) ∧
      ¬ ∃ (q : ↥(closedForms n X)) (k : ℝ), IsKahler q ∧
        classOf n X q = classOf n X p ∧ 0 < k ∧ ∀ x, relativeDet hp q x = k * ρ x := by
  classical
  let f := fun x ↦ if x ∈ s then (1 : ℝ) else 2
  have hf (x : X) : ∀ᶠ y in 𝓝 x, f y = f x := by
    by_cases hx : x ∈ s
    · filter_upwards [hs.isOpen.eventually_mem hx] with y hy
      simp only [f, ite_eq_left hx, ite_eq_left hy]
    · filter_upwards [hs.isClosed.isOpen_compl.eventually_mem hx] with y hy
      simp only [f, ite_eq_right hx, ite_eq_right (show y ∉ s from hy)]
  let ρ : FunR := ⟨f, fun x ↦ (contMDiffAt_const (c := f x)).congr_of_eventuallyEq (hf x)⟩
  refine ⟨ρ, fun x ↦ ?_, ?_⟩
  · change 0 < f x
    unfold f
    split <;> norm_num
  rintro ⟨q,k,hq,hc,_,he⟩
  have ha : k * 1 = 1 := multiplier_on_clopen hp hq hc hs h₁ fun x hx ↦
    (he x).trans (congrArg (k * ·) (ite_eq_left hx))
  have hb : k * 2 = 1 := multiplier_on_clopen hp hq hc hs.compl h₂ fun x hx ↦
    (he x).trans (congrArg (k * ·) (ite_eq_right (show x ∉ s from hx)))
  linarith

/-- The obstruction occurs in each dimension admitting a nonempty compact
Kähler manifold, by taking two disjoint copies. -/
theorem disjoint_density_counterexample [Nonempty X] (hp : IsKahler p) :
    ∃ (b : ↥(closedForms n (X ⊕ X))) (hb : IsKahler b)
      (ρ : C^∞⟮𝓘(ℝ, V), X ⊕ X; 𝓘(ℝ, ℝ), ℝ⟯), (∀ x, 0 < ρ x) ∧
      ¬ ∃ (q : ↥(closedForms n (X ⊕ X))) (k : ℝ), IsKahler q ∧
        classOf n (X ⊕ X) q = classOf n (X ⊕ X) b ∧ 0 < k ∧
        ∀ x, relativeDet hb q x = k * ρ x := by
  obtain ⟨b,hb⟩ := (ddbar_disjoint_union_counterexample hp).1
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨b, hb, incompatible_density hb isClopen_range_inl ⟨Sum.inl x,x,rfl⟩ ⟨Sum.inr x, by simp⟩⟩

end KAWA.Yau
