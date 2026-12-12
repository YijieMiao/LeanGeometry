module

public import LeanWorkspace.KAWA.SingularSpeed
public import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! # The continuous terminal potential and a quantitative uniform estimate -/

public section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "M(" m ")" => Matrix (Fin m) (Fin m) ℂ
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ}

open scoped ComplexOrder MatrixOrder
variable {χ : ↥(closedForms n X)} {ε S : ℝ} {u : X → ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯

theorem terminal_potential_of_speed (hw : IsKahlerRicciFlow w₀ w T) (hT : 0 < T) (Ω : PositiveVolume n X)
    {K : Set X} {A : ℝ} (hA : 0 < A)
    (hd : ∀ t ∈ Ico 0 T, ∀ x ∈ K, |kahlerLog (w t) Ω x| ≤ A) :
    let φ := flowPotential hw.1 hw.2.2.choose Ω
    ∃ f : X → ℝ, ContinuousOn f K ∧ TendstoUniformlyOn (fun s ↦ ⇑(φ s)) f (𝓝[<] T) K ∧
      ∀ t ∈ Ico 0 T, ∀ x ∈ K, |f x - φ t x| ≤ A * (T - t) := by
  intro φ
  have hl (x : X) (hx : x ∈ K) :
      LipschitzOnWith ⟨A,hA.le⟩ (fun t ↦ φ t x) (Ico 0 T) := by
    apply (convex_Ico 0 T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun t ↦ kahlerLog (w t) Ω x)
    · exact fun _ ht ↦ flowPotential_deriv hw.1 hw.2.2.choose Ω ht x
    · intro t ht
      change ‖kahlerLog (w t) Ω x‖ ≤ A
      rw [Real.norm_eq_abs]
      exact hd t ht x hx
  classical
  choose g hg he using fun x : K ↦ (hl _ x.property).extend_real
  let f := fun x ↦ if hx : x ∈ K then g ⟨x,hx⟩ T else 0
  have hbound (t : ℝ) (ht : t ∈ Ico 0 T) (x : X) (hx : x ∈ K) :
      |f x - φ t x| ≤ A * (T-t) := by
    have h := (hg ⟨x,hx⟩).dist_le_mul T t
    rw [Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr ht.2)] at h
    dsimp only [f]
    rw [dite_eq_left hx]
    rw [← he ⟨x,hx⟩ ht] at h
    exact h
  have hlim : TendstoUniformlyOn (fun s ↦ ⇑(φ s)) f (𝓝[<] T) K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have ha : Tendsto (fun t ↦ A * (T-t)) (𝓝[<] T) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := A)).mul
        ((tendsto_const_nhds (x := T)).sub (show Tendsto (fun t ↦ t) (𝓝[<] T) (𝓝 T) from nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT),
      ha.eventually (gt_mem_nhds hε)] with t ht ht₀ he'
    intro x hx
    rw [Real.dist_eq]
    exact (hbound t ⟨le_of_lt ht₀,ht⟩ x hx).trans_lt he'
  exact ⟨f,hlim.continuousOn (Eventually.frequently (Eventually.of_forall fun t ↦
    (φ t).contMDiff.continuous.continuousOn)),hlim,hbound⟩

theorem initial_terminal_potential (h₀ : IsKahler w₀) (hpos : 0 < flowTime w₀)
    (hgap : flowTime w₀ < classTime n X w₀ (firstChernClass w₀ h₀)) :
    let T := (flowTime w₀).toReal
    ∃ (S : ℝ) (χ : ↥(closedForms n X)) (Ω : PositiveVolume n X) (A : ℝ),
      T < S ∧ (∀ t ∈ Icc 0 S, IsKahler (w₀ + t • χ)) ∧ ricciVolume Ω = -χ ∧ 0 < A ∧
      ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
        let φ := flowPotential hw.1 hw.2.2.choose Ω
        ∃! f : X → ℝ, Continuous f ∧ TendstoUniformly (fun s ↦ ⇑(φ s)) f (𝓝[<] T) ∧
          ∀ t ∈ Ico 0 T, ∀ x : X, |f x - φ t x| ≤ A * (T - t) := by
  intro T
  obtain ⟨hT,S,χ,Ω,hTS,_,hB,hχ⟩ := initial_background h₀ hpos hgap
  obtain ⟨A,hA,h⟩ := flow_speed_bound hT hTS hB Ω hχ
  refine ⟨S,χ,Ω,A,hTS,hB,hχ,hA,?_⟩
  intro w hw φ
  obtain ⟨f,hf,hlim,hbound⟩ := terminal_potential_of_speed hw hT Ω (K := univ) hA
    (fun t ht x _ ↦ h w hw t ht x)
  rw [tendstoUniformlyOn_univ] at hlim
  refine ⟨f,⟨continuousOn_univ.mp hf,hlim,fun t ht x ↦ hbound t ht x (mem_univ _)⟩,?_⟩
  rintro g ⟨_,hg,_⟩
  exact funext fun x ↦ tendsto_nhds_unique (hg.tendsto_at x) (hlim.tendsto_at x)

theorem singular_terminal_potential (hT : 0 < T) (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ)
    (hu : Continuous u) (hn : ∀ x, 0 ≤ u x) (hb : ∀ x, u x ≤ 1)
    (hreg : ∀ x, 0 < u x → ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ u) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → 0 < u (e.val.symm z) →
      ε • metricMatrix w₀ e z ≤ metricMatrix (w₀ + T • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ u) ∘ e.val.symm)) z)) :
    ∀ K : Set X, IsCompact K → K ⊆ {x | 0 < u x} → ∃ A : ℝ, 0 < A ∧
      ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
        let φ := flowPotential hw.1 hw.2.2.choose Ω
        ∃ f : X → ℝ, ContinuousOn f K ∧ TendstoUniformlyOn (fun s ↦ ⇑(φ s)) f (𝓝[<] T) K ∧
          ∀ t ∈ Ico 0 T, ∀ x ∈ K, |f x - φ t x| ≤ A * (T - t) := by
  intro K hK hKU
  obtain ⟨A,hA,h⟩ := singular_speed_lower hT h₀ Ω hχ hu hn hb hreg hε hbar
  obtain ⟨B,hB,hφ⟩ := finite_time_upper h₀ Ω hT
  have hc : ContinuousOn (fun x ↦ A * Real.log (u x) - A) K :=
    (continuousOn_const.mul (hu.continuousOn.log (fun x hx ↦ (show 0 < u x from hKU hx).ne'))).sub
      continuousOn_const
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hc
  have hC := hB.trans_le (le_max_left B M)
  refine ⟨max B M,hC,?_⟩
  intro w hw φ
  refine terminal_potential_of_speed hw hT Ω hC ?_
  intro t ht x hx
  have hi := (hφ w hw _ (flowPotential_zero hw.1 hw.2.2.choose Ω hT)
    (fun _ hs ↦ flowPotential_deriv hw.1 hw.2.2.choose Ω hs) t ht x).2
  rw [(flowPotential_deriv hw.1 hw.2.2.choose Ω ht x).derivWithin (uniqueDiffOn_Ico 0 T t ht)] at hi
  have hm := hM x hx
  rw [Real.norm_eq_abs] at hm
  exact abs_le.mpr ⟨(abs_le.mp (hm.trans (le_max_right B M))).1.trans (h w hw t ht x (hKU hx)),
    hi.trans (le_max_left _ _)⟩

end KAWA
