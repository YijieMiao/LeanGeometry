module

public import LeanWorkspace.KAWA.TraceEvolution
public import LeanWorkspace.KAWA.MetricEquivalence

/-! # KAWA Theorem 3.9 and Corollary 3.10 -/

public section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "M(" m ")" => Matrix (Fin m) (Fin m) ℂ
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ}

/-- Uniform bounds on any interval admitting a Kähler background up to a later time.
The solution need not extend up to that time. -/
theorem flow_trace_and_metric_bounds {χ : ↥(closedForms n X)} {S : ℝ} (hT : 0 < T) (hTS : T < S)
    (hB : ∀ t ∈ Icc 0 S, IsKahler (w₀ + t • χ)) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (h₀ : IsKahler w₀) :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧
      ∀ (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlow w₀ w T → ∀ t ∈ Ico 0 T,
        (∀ x : X, metricTrace h₀ (w t) x ≤ M) ∧
        ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : Fin n → ℂ,
          C⁻¹ * w₀.val e z ![v, Complex.I • v] ≤ (w t).val e z ![v, Complex.I • v] ∧
          (w t).val e z ![v, Complex.I • v] ≤ C * w₀.val e z ![v, Complex.I • v] := by
  by_cases hn : n = 0
  · subst n
    refine ⟨1,1,one_pos,one_pos,?_⟩
    intro w hw t ht
    constructor
    · intro x
      let e : Chart 0 X := ⟨chartAt V(0) x, chart_mem_atlas _ _⟩
      have hx : x ∈ e.val.source := mem_chart_source _ _
      have h := congrArg Complex.re (metricTrace_apply h₀ (w t) e (e.val.map_source hx))
      rw [e.val.left_inv hx, Complex.ofReal_re] at h
      rw [h]
      simp [Matrix.trace]
    · intro e z hz v
      have hv : v = 0 := Subsingleton.elim _ _
      subst v
      have hzero (a : ↥(closedForms 0 X)) : a.val e z ![(0 : V(0)), Complex.I • (0 : V(0))] = 0 :=
        (a.val e z).map_coord_zero (0 : Fin 2) rfl
      simp only [hzero, mul_zero, le_refl, and_self]
  let : NeZero n := ⟨hn⟩
  obtain ⟨C₀,hC₀,hheat⟩ := log_trace_heat h₀
  obtain ⟨M,hM,h⟩ := flow_trace_bound_of_log_heat hT hTS hB Ω hχ h₀ C₀ hC₀
  obtain ⟨C,hC,hc⟩ :=
    uniform_metric_comparison_of_trace (NeZero.pos n) hT hTS hB Ω hχ h₀ M hM
  refine ⟨M,C,hM,hC,?_⟩
  intro w hw t ht
  have htr := h w hw (hheat T w hw)
  exact ⟨htr t ht, hc w hw htr t ht⟩

/-- Theorem 3.9 under the standing assumptions of §3.4. -/
theorem initial_trace_bound (h₀ : IsKahler w₀) (hpos : 0 < flowTime w₀)
    (hgap : flowTime w₀ < classTime n X w₀ (firstChernClass w₀ h₀)) :
    let T := (flowTime w₀).toReal
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlow w₀ w T →
      ∀ t ∈ Ico 0 T, (⨆ x : X, metricTrace h₀ (w t) x) ≤ C := by
  intro T
  obtain ⟨hT,S,χ,Ω,hTS,_,hB,hχ⟩ := initial_background h₀ hpos hgap
  obtain ⟨M,_,hM,_,h⟩ := flow_trace_and_metric_bounds hT hTS hB Ω hχ h₀
  exact ⟨M,hM,fun w hw t ht ↦ Real.iSup_le (h w hw t ht).1 hM.le⟩

/-- Corollary 3.10 on every chart and every tangent vector, including zero. -/
theorem initial_metric_equivalence (h₀ : IsKahler w₀) (hpos : 0 < flowTime w₀)
    (hgap : flowTime w₀ < classTime n X w₀ (firstChernClass w₀ h₀)) :
    let T := (flowTime w₀).toReal
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlow w₀ w T →
      ∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : Fin n → ℂ,
        C⁻¹ * w₀.val e z ![v, Complex.I • v] ≤ (w t).val e z ![v, Complex.I • v] ∧
        (w t).val e z ![v, Complex.I • v] ≤ C * w₀.val e z ![v, Complex.I • v] := by
  intro T
  obtain ⟨hT,S,χ,Ω,hTS,_,hB,hχ⟩ := initial_background h₀ hpos hgap
  obtain ⟨_,C,_,hC,h⟩ := flow_trace_and_metric_bounds hT hTS hB Ω hχ h₀
  exact ⟨C,hC,fun w hw t ht ↦ (h w hw t ht).2⟩

end KAWA
