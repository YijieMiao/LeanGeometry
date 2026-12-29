module

public import SectionLocalBounds
public import OpenSubset
import all OpenSubset
import all LeanGeometry.Geometry.Kahler.ComponentPotential
import all EndMetricJets

/-!
# Smooth convergence on open regions of local metric comparison

For KAWA §4.2, first identify the pointwise limit of the potential at
each regular point. Compactness of the jets gives smooth convergence on
the whole open submanifold. The limit form is constructed by restriction
and the potential equation and inherits strict positivity on singletons.
-/

public section
noncomputable section
namespace KAWA
open Complex Matrix Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder Topology ENNReal

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1400000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ


variable {w : ℝ → ↥(closedForms n X)} {T : ℝ}
open TopologicalSpace
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯
local notation "FunU" U:arg => C^∞⟮𝓘(ℝ, V), U; 𝓘(ℝ, ℝ), ℝ⟯


private def restrictScalar (U : Opens X) (f : FunR) : FunU U :=
  ⟨fun x ↦ f x.val, f.contMDiff.comp contMDiff_subtype_val⟩

variable (U : Opens X) [Nonempty U]

omit [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, V) ω X] in
private theorem scalar_restriction_germ (f : FunR) (e : Chart n U) {z : V} (hz : z ∈ e.val.target) :
    (restrictScalar U f ∘ e.val.symm) =ᶠ[𝓝 z] (f ∘ (ambientChart e).val.symm) := by
  filter_upwards [e.val.open_target.mem_nhds hz] with y hy
  change f (e.val.symm y).val = f _
  rw [ambientChart_inv e hy]

private theorem local_potential_limit (hb : IsKahler b) (hw : IsKahlerRicciFlow b w T)
    (hT : 0 < T) (hc : ∀ K : Set X, IsCompact K → K ⊆ U → ∃ A : ℝ, 0 < A ∧
      ∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ K → ∀ v : V,
        A⁻¹ * b.val e z ![v,I • v] ≤ (w t).val e z ![v,I • v] ∧
        (w t).val e z ![v,I • v] ≤ A * b.val e z ![v,I • v]) (Ω : PositiveVolume n X) :
    let φ := flowPotential hw.1 hw.2.2.choose Ω
    ∃ f : FunU U, ∀ (e : Chart n U) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
      TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m
        (restrictScalar U (φ t) ∘ e.val.symm))
        (iteratedFDeriv ℝ m (f ∘ e.val.symm)) (𝓝[<] T) K := by
  intro φ
  have hp (x : U) : ∃ a, Tendsto (fun t ↦ restrictScalar U (φ t) x) (𝓝[<] T) (𝓝 a) := by
    let i := achart V x.val
    have hx : x.val ∈ i.val.source := mem_chart_source _ _
    have hx' : i.val x.val ∈ i.val.target := i.val.map_source hx
    obtain ⟨C,hC⟩ := log_coordinate_bound_on_open hb hw hT U hc Ω i isCompact_singleton
      (singleton_subset_iff.mpr hx') (by
        rintro _ rfl
        rw [i.val.left_inv hx]
        exact x.property) 0
    have hd : ∀ t ∈ Ico 0 T, ∀ y ∈ ({x.val} : Set X), |kahlerLog (w t) Ω y| ≤ |C| + 1 := by
      intro t ht y hy
      obtain rfl := mem_singleton_iff.mp hy
      have hc' := hC t ht _ (mem_singleton _)
      rw [norm_iteratedFDeriv_zero, Function.comp_apply, i.val.left_inv hx,Real.norm_eq_abs] at hc'
      exact (hc'.trans (le_abs_self _)).trans (le_add_of_nonneg_right zero_le_one)
    obtain ⟨g,_,hg,_⟩ := terminal_potential_of_speed hw hT Ω (by positivity) hd
    exact ⟨g x.val,hg.tendsto_at (mem_singleton _)⟩
  choose f hf using hp
  suffices h : ∀ (e : Chart n U) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
      ∃ C : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ m (restrictScalar U (φ t) ∘ e.val.symm) z‖ ≤ C by
    obtain ⟨hs,hlim⟩ := smooth_potential_of_pointwise (𝓝[<] T)
      (fun t ↦ restrictScalar U (φ t)) f hf h
    exact ⟨⟨f,hs⟩,hlim⟩
  intro e m K hk hs
  obtain ⟨C,hC⟩ := log_coordinate_bound_on_open hb hw hT U hc Ω (ambientChart e) hk
    (fun _ hz ↦ ambientChart_target e (hs hz)) (by
      intro z hz
      rw [← ambientChart_inv e (hs hz)]
      exact (e.val.symm z).property) m
  refine ⟨|C| * T,?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)] with t ht ht₀
  intro z hz
  rw [((scalar_restriction_germ U (φ t) e (hs hz)).iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
  exact flowPotential_spatial_bound hw Ω (ambientChart e) (ambientChart_target e (hs hz)) m
    (fun s hs ↦ hC s hs z hz) (t := t) ⟨le_of_lt ht₀,ht⟩

open OpenDomain (restrictForm)

omit [CompactSpace X] [T2Space X] in
private theorem restrict_potential (χ : ↥(closedForms n X)) (t : ℝ) (f : FunR) :
    restrictForm U (b + t • χ + ddC n X f) =
    restrictForm U b + t • restrictForm U χ + ddC n U (restrictScalar U f) := by
  apply closedForm_ext
  intro e z hz
  rw [show (restrictForm U (b + t • χ + ddC n X f)).val e z = _
    from (restrictedData_eq (b + t • χ + ddC n X f).val e hz).eq_of_nhds]
  change b.val _ z + t • χ.val _ z + (ddC n X f).val (ambientChart e) z =
    restrictedData b.val e z + t • restrictedData χ.val e z +
      (ddC n U (restrictScalar U f)).val e z
  rw [(restrictedData_eq b.val e hz).eq_of_nhds,(restrictedData_eq χ.val e hz).eq_of_nhds,
    ddC_apply _ _ hz, ddC_apply _ _ (ambientChart_target e hz)]
  exact congrArg (_ + ·) (((scalar_restriction_germ U f e hz).fderiv (𝕜 := ℝ)).fun_comp
    (dC (Fin n))).extDeriv_eq.symm

/-- Smooth convergence of real two-forms on the open submanifold.
All orders and all compact subsets of all chart targets are tested. -/
@[expose] def SmoothTerminalOn (w : ℝ → ↥(closedForms n X)) (T : ℝ)
    (a : ↥(closedForms n U)) : Prop :=
  ∀ (e : Chart n U) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
    TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m ((restrictForm U (w t)).val e))
      (iteratedFDeriv ℝ m (a.val e)) (𝓝[<] T) K

private theorem local_limit_form (hb : IsKahler b) (hw : IsKahlerRicciFlow b w T)
    (hT : 0 < T) (hc : ∀ K : Set X, IsCompact K → K ⊆ U → ∃ A : ℝ, 0 < A ∧
      ∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ K → ∀ v : V,
        A⁻¹ * b.val e z ![v,I • v] ≤ (w t).val e z ![v,I • v] ∧
        (w t).val e z ![v,I • v] ≤ A * b.val e z ![v,I • v]) (Ω : PositiveVolume n X)
    (χ : ↥(closedForms n X)) (hχ : ricciVolume Ω = -χ) :
    ∃ a : ↥(closedForms n U), SmoothTerminalOn U w T a := by
  let φ := flowPotential hw.1 hw.2.2.choose Ω
  obtain ⟨f,hjet⟩ := local_potential_limit U hb hw hT hc Ω
  refine ⟨restrictForm U b + T • restrictForm U χ + ddC n U f,?_⟩
  intro e m K hK hs
  have hc : ContinuousOn (iteratedFDeriv ℝ m ((OpenDomain.restrictForm U χ).val e)) K :=
    fun z hz ↦ (((OpenDomain.restrictForm U χ).property.2.1 e z (hs hz)).1.continuousAt_iteratedFDeriv
      (by simp)).continuousWithinAt
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc
  have hd := hjet e (m + 2) K hK hs
  rw [tendstoUniformlyOn_iff_tendsto, tendsto_uniformity_iff_dist_tendsto_zero] at hd ⊢
  have ht : Tendsto Prod.fst ((𝓝[<] T) ×ˢ principal K) (𝓝 T) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hu := (((tendsto_const_nhds (x := T)).sub ht).norm.mul_const B).add
    (hd.const_mul ‖ddCOfHessian n‖)
  simp only [sub_self, norm_zero, zero_mul, mul_zero, add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
  rw [eventually_prod_principal_iff]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)] with t ht ht₀
  intro z hz
  rw [hw.potential_form Ω hχ (t := t) ⟨le_of_lt ht₀,ht⟩, restrict_potential]
  exact (dist_form_jet_le _ _ T t f (restrictScalar U (φ t)) e m (hs hz)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hB z hz) (norm_nonneg _)) le_rfl)


/-- Smooth comparison-region limit for KAWA Proposition 4.7 and Corollary 4.8.
Metric equivalence on compacts gives an actual Kähler metric on the open set. -/
theorem local_metric_limit (hb : IsKahler b) (hw : IsKahlerRicciFlow b w T)
    (hT : 0 < T) (W : Opens X) [Nonempty W]
    (hc : ∀ K : Set X, IsCompact K → K ⊆ W → ∃ A : ℝ, 0 < A ∧
      ∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ K → ∀ v : V,
        A⁻¹ * b.val e z ![v,I • v] ≤ (w t).val e z ![v,I • v] ∧
        (w t).val e z ![v,I • v] ≤ A * b.val e z ![v,I • v]) :
    ∃ a : ↥(closedForms n W), OpenDomain.IsKahler a ∧ SmoothTerminalOn W w T a := by
  let Ω := kahlerVolume b hb
  obtain ⟨a,ha⟩ := local_limit_form W hb hw hT hc Ω (-ricciVolume Ω) (neg_neg _).symm
  refine ⟨a,?_,ha⟩
  intro e z hz v hv
  let x := (e.val.symm z).val
  obtain ⟨A,hA,hcA⟩ := hc {x} isCompact_singleton (singleton_subset_iff.mpr (e.val.symm z).property)
  have he : (ambientChart e).val.symm z ∈ ({x} : Set X) :=
    mem_singleton_iff.mpr (ambientChart_inv e hz).symm
  have hu := (ha e 0 {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at
    (mem_singleton z)
  have hv' : Tendsto (fun t ↦ (restrictForm W (w t)).val e z ![v,I • v])
      (𝓝[<] T) (𝓝 (a.val e z ![v,I • v])) :=
    ((ContinuousAlternatingMap.apply ℝ V ℝ ![v,I • v]).continuous.tendsto _).comp
      (((continuousMultilinearCurryFin0 ℝ V _).continuous.tendsto _).comp hu)
  refine lt_of_lt_of_le (mul_pos (inv_pos.mpr hA) (hb _ _ (ambientChart_target e hz) v hv))
    (ge_of_tendsto hv' ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)] with t ht ht₀
  change _ ≤ restrictedData (w t).val e z _
  rw [(restrictedData_eq (w t).val e hz).eq_of_nhds]
  exact (hcA t ⟨le_of_lt ht₀,ht⟩ _ z (ambientChart_target e hz) he v).1

end KAWA
