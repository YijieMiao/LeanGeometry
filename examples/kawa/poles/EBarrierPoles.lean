module

public import ESuperlevel
public import EPositivePatch

/-! # The numerical null locus lies in every strict barrier's pole set

Collins–Tosatti, Kähler currents and null loci, Theorem 2.5, compact
Kähler case for potentials smooth off the poles. This proof uses smooth
truncation in nef perturbations in place of non-pluripolar products.
The existence of resolutions is kept separate.
-/

public section
noncomputable section
namespace KAWA.CT
open Filter Set Function IsManifold
open scoped Manifold Topology ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 2100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)}
local notation "Q" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Q), X; 𝓘(ℝ, ℝ), ℝ⟯

variable {u : X → WithBot ℝ} {c : ℝ}
variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y] [T2Space Y] [CompactSpace Y]
  {b : ↥(closedForms m Y)}
local notation "P" => (Fin m → ℂ)
local notation "F" => C^ω⟮𝓘(ℂ,P), Y; 𝓘(ℂ,Q), X⟯

/-- No analyticity assumption on the poles or immersion assumption at
the point under consideration is necessary. -/
theorem image_poles_of_top_zero (hp : IsKahler p) (ha : IsNef n X (classOf n X α))
    (hu : UpperSemicontinuous u)
    (hf : ∀ x, u x ≠ ⊥ → ContinuousAt u x ∧
      ContMDiffAt 𝓘(ℝ, Q) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (u y).unbotD 0) x)
    (hc : 0 < c)
    (hl : ∀ (e : Chart n X) z, z ∈ e.val.target → u (e.val.symm z) ≠ ⊥ →
      c • metricMatrix p e z ≤ metricMatrix α e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (u y).unbotD 0) ∘ e.val.symm)) z))
    [PreconnectedSpace Y] (hb : IsKahler b) (f : F) {y : Y}
    (hi : Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f y))
    (hz : topPowerIntegral hb (holomorphicPull f α) = 0) :
    range f ⊆ {x | u x = ⊥} := by
  rintro _ ⟨z,rfl⟩
  change u (f z) = ⊥
  by_contra hx
  obtain ⟨s,hs⟩ := WithBot.ne_bot_iff_exists.mp hx
  have ht : (↑(s - 1) : WithBot ℝ) < u (f z) := by
    rw [← hs]
    exact WithBot.coe_lt_coe.mpr (sub_lt_self _ one_pos)
  obtain ⟨U,hU,ho,hzU⟩ := mem_nhds_iff.mp ((hf _ hx).1.eventually (lt_mem_nhds ht))
  obtain ⟨w,hiw,hw⟩ := (dense_injective_mfderiv f hi).exists_mem_open
    (ho.preimage f.contMDiff.continuous) ⟨z,hzU⟩
  refine (ne_of_gt (positive_of_patch (α := α) hp hb f hiw ho hw hc ?_)) hz
  intro δ hd
  obtain ⟨q,hq,he,hbnd⟩ := strict_superlevel hp ha hu hf hc hl (s - 1) δ hd
  exact ⟨q,hq,he,fun i t h h' ↦ hbnd i t h (le_of_lt (hU h'))⟩

/-- One supplied resolution suffices for the whole variety, including
its singular points. -/
theorem poles_of_regular_zero (hp : IsKahler p) (ha : IsNef n X (classOf n X α))
    (hu : UpperSemicontinuous u)
    (hf : ∀ x, u x ≠ ⊥ → ContinuousAt u x ∧
      ContMDiffAt 𝓘(ℝ, Q) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (u y).unbotD 0) x)
    (hc : 0 < c)
    (hl : ∀ (e : Chart n X) z, z ∈ e.val.target → u (e.val.symm z) ≠ ⊥ →
      c • metricMatrix p e z ≤ metricMatrix α e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (u y).unbotD 0) ∘ e.val.symm)) z))
    [PreconnectedSpace Y] (hb : IsKahler b) {V : Set X} {D : Set Y} {r : X → Y}
    {f : F} (h : OverRegular V f D r) (hz : regularIntegral m V α = 0) :
    V ⊆ {x | u x = ⊥} := by
  obtain ⟨y,hy⟩ := Set.nonempty_compl.mpr h.proper_set
  rw [← h.image]
  exact image_poles_of_top_zero hp ha hu hf hc hl hb f (immersion_off_exceptional h hy)
    ((integral_on_resolution hb α h).symm.trans hz)

/-- Containment for the intrinsic integral definition of (2.4) with
compact Kähler resolutions. There is no dependence on a flow. -/
theorem integralNull_subset_poles (hp : IsKahler p) (ha : IsNef n X (classOf n X α))
    (hu : UpperSemicontinuous u)
    (hf : ∀ x, u x ≠ ⊥ → ContinuousAt u x ∧
      ContMDiffAt 𝓘(ℝ, Q) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (u y).unbotD 0) x)
    (hc : 0 < c)
    (hl : ∀ (e : Chart n X) z, z ∈ e.val.target → u (e.val.symm z) ≠ ⊥ →
      c • metricMatrix p e z ≤ metricMatrix α e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (u y).unbotD 0) ∘ e.val.symm)) z))
    (hr : HasModifications n X) : integralNull α ⊆ {x | u x = ⊥} := by
  rintro x ⟨m,V,hm,hV,ho,hx,hz⟩
  obtain ⟨R⟩ := hr m V hm hV ho
  let := R.top
  let := R.charts
  let := R.man
  let := R.haus
  let := R.compact
  let := R.connected
  exact poles_of_regular_zero hp ha hu hf hc hl R.positive R.regular hz hx

end KAWA.CT
