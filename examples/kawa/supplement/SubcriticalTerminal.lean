module

public import PotentialBounds

/-!
# Smooth Kähler limits below the end of the background interval

KAWA §3.4. Start with any flow up to T whose chosen background is
Kähler up to some S > T. The speed yields uniform convergence. Bounds for
all spatial derivatives identify the limit in charts, and the metric
lower bound persists under convergence of the second derivatives.
-/

public section
noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b χ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1024

/-- The terminal potential on a subcritical interval, with convergence
in arbitrary charts and in each intrinsic order of §2.3. -/
theorem subcritical_terminal (hb : IsKahler b) (hT : 0 < T) {S : ℝ} (hTS : T < S)
    (hB : ∀ t ∈ Icc 0 S, IsKahler (b + t • χ)) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (hw : IsKahlerRicciFlow b w T) :
    let φ := flowPotential hw.1 hw.2.2.choose Ω
    ∃! f : FunR, IsKahler (b + T • χ + ddC n X f) ∧
      TendstoUniformly (fun s ↦ ⇑(φ s)) (⇑f) (𝓝[<] T) ∧
      (∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
        TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m (φ t ∘ e.val.symm))
          (iteratedFDeriv ℝ m (f ∘ e.val.symm)) (𝓝[<] T) K) ∧
      (∀ k, Tendsto (fun t ↦ scalarCKNorm b (φ t - f) k) (𝓝[<] T) (𝓝 0)) := by
  intro φ
  obtain ⟨A,hA,hspeed⟩ := flow_speed_bound hT hTS hB Ω hχ
  obtain ⟨f,_,hlim,_⟩ := terminal_potential_of_speed hw hT Ω (K := univ) hA
    (fun t ht x _ ↦ hspeed w hw t ht x)
  rw [tendstoUniformlyOn_univ] at hlim
  obtain ⟨_,C,_,hC,hcomp⟩ := flow_trace_and_metric_bounds hT hTS hB Ω hχ hb
  have hbounds (e : Chart n X) (m : ℕ) (K : Set V) (hk : IsCompact K) (hs : K ⊆ e.val.target) :
      ∃ D : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (φ t ∘ e.val.symm) z‖ ≤ D := by
    obtain ⟨D,hD⟩ := subcritical_potential_chart hb hT hTS hB Ω hχ e hk hs m
    refine ⟨D,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)] with t ht ht₀
    exact hD w hw t ⟨le_of_lt ht₀,ht⟩
  obtain ⟨hd,hjets⟩ := smooth_potential_of_pointwise (𝓝[<] T) φ f
    (fun x ↦ hlim.tendsto_at x) hbounds
  let g : FunR := ⟨f,hd⟩
  have h₂ (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :=
    (hjets e 2 {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at (mem_singleton z)
  have hpos : IsKahler (b + T • χ + ddC n X g) := by
    intro e z hz v hv
    have h := terminal_form_limit hw hT Ω hχ g h₂ e z hz
    have he := ((ContinuousAlternatingMap.apply ℝ V ℝ ![v,Complex.I • v]).continuous.tendsto _).comp h
    apply lt_of_lt_of_le (mul_pos (inv_pos.mpr hC) (hb e z hz v hv))
    apply ge_of_tendsto he
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)] with t ht ht₀
    exact ((hcomp w hw t ⟨le_of_lt ht₀,ht⟩).2 e z hz v).1
  refine ⟨g,⟨hpos,hlim,hjets,tendsto_scalarCKNorm_sub hb φ g hjets⟩,?_⟩
  rintro a ⟨_,ha,_,_⟩
  exact ContMDiffMap.ext fun x ↦ tendsto_nhds_unique (ha.tendsto_at x) (hlim.tendsto_at x)

end KAWA
