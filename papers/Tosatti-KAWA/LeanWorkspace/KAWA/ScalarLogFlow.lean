module

public import LeanWorkspace.KAWA.MongeAmpere
public import LeanWorkspace.KAWA.FlowMaximal
import LeanWorkspace.KAWA.PotentialBound
import all LeanWorkspace.KAWA.PositiveOpen
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Order

/-!
# From the scalar parabolic equation to the flow in KAWA §3.3

The equation only uses a real function on the space-time cylinder and
its derivatives in charts. A clopen argument supplies the positivity of
the perturbed metric throughout the interval, including in dimension zero.
This reduces geometric short-time existence to the scalar existence problem.
-/

public section
namespace KAWA
open Filter Set Matrix IsManifold
open scoped Manifold ContDiff Topology ComplexOrder Matrix.Norms.Elementwise

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
variable {T : ℝ} {w : ℝ → ↥(closedForms n X)} {w₀ χ : ↥(closedForms n X)}
variable {f : X × ℝ → ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- Time regularity includes the one-sided derivative at zero. -/
theorem SmoothScalarFamily.contDiffOn_time (hf : SmoothScalarFamily (n := n) f T)
    (x : X) : ContDiffOn ℝ ∞ (fun s ↦ f (x,s)) (Ico 0 T) := by
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  intro t ht
  obtain ⟨G,hG,he⟩ := hf e t (e.val x) ht (e.val.map_source hx)
  have hi : Tendsto (fun s : ℝ ↦ (s, e.val x)) (𝓝[Ico 0 T] t)
      (𝓝[Ico 0 T ×ˢ e.val.target] (t,e.val x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_id.prodMk continuous_const).continuousAt.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨hs, e.val.map_source hx⟩
  have he' : (fun s ↦ f (x,s)) =ᶠ[𝓝[Ico 0 T] t] fun s ↦ G (s,e.val x) := by
    simpa only [Filter.EventuallyEq, e.val.left_inv hx] using hi.eventually he
  exact (hG.comp t (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt.congr_of_eventuallyEq
    he' (he'.eq_of_nhdsWithin ht)

private theorem smoothLevi {D : ℝ × V(n) → V(n) →L[ℝ] V(n) →L[ℝ] ℝ}
    {p : ℝ × V(n)} (hD : ContDiffAt ℝ ∞ D p) :
    ContDiffAt ℝ ∞ (fun y ↦ leviMatrix (D y)) p := by
  refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
  let u : V(n) := Pi.single i 1
  let v : V(n) := Pi.single j 1
  have h (a b : V(n)) : ContDiffAt ℝ ∞ (fun y ↦ D y a b) p :=
    (hD.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp p
    ((((h u v).add (h (Complex.I • u) (Complex.I • v))).div_const 4).prodMk
      (((h (Complex.I • u) v).sub (h u (Complex.I • v))).div_const 4))

variable [IsManifold 𝓘(ℂ, V(n)) ω X]

/-- Every time slice of a smooth real space-time potential is globally smooth. -/
theorem SmoothScalarFamily.contMDiff_slice (hf : SmoothScalarFamily (n := n) f T)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContMDiff 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (fun x ↦ f (x,t)) := by
  let : IsManifold 𝓘(ℝ, V(n)) ∞ X := real_smooth_manifold
  intro x
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have he := subset_maximalAtlas (I := 𝓘(ℝ, V(n))) (n := ∞) e.property
  have hd := contMDiffAt_iff_contDiffAt.mpr (e.val.open_target.contDiffOn_iff.mp
    ((hf e).contDiffOn_slice e.val.open_target ht) (e.val.map_source hx))
  apply (hd.comp x (contMDiffAt_of_mem_maximalAtlas he hx)).congr_of_eventuallyEq
  filter_upwards [e.val.open_source.eventually_mem hx] with y hy
  simp only [Function.comp_apply, e.val.left_inv hy]

/-- The reconstructed family of forms has jointly smooth coefficients. -/
theorem smoothMetricFamily_of_potential (w₀ χ : ↥(closedForms n X)) {φ : ℝ → FunR}
    (hf : SmoothScalarFamily (n := n) (fun p ↦ φ p.2 p.1) T) :
    SmoothMetricFamily (fun t ↦ w₀ + t • χ + ddC n X (φ t)) T := by
  intro e t z ht hz
  obtain ⟨G,hG,he⟩ := smoothMetricFamily_affine w₀ χ T e t z ht hz
  obtain ⟨D,hD,he'⟩ :=
    (((hf e).fderiv_space e.val.open_target).fderiv_space e.val.open_target) t z ht hz
  refine ⟨fun p ↦ G p + leviMatrix (D p), hG.add (smoothLevi hD), ?_⟩
  filter_upwards [he, he', self_mem_nhdsWithin] with p h₁ h₂ hp
  rw [metricMatrix_add, metricMatrix_ddC _ e hp.2]
  exact congrArg₂ (· + ·) h₁ (congrArg leviMatrix h₂)

variable [T2Space X] [CompactSpace X]

/-- A continuous log determinant along a smooth path precludes exit from
the Kähler cone. This also handles the totalized value of real log at zero. -/
theorem SmoothMetricFamily.isKahler_of_continuous_logdet (hw : SmoothMetricFamily w T)
    (h₀ : IsKahler (w 0)) (Ω : PositiveVolume n X)
    (hc : ∀ (e : Chart n X) z, z ∈ e.val.target → ContinuousOn
      (fun t ↦ Real.log ((n.factorial : ℝ) * (metricMatrix (w t) e z).det.re /
        Ω.density e z)) (Ico 0 T)) :
    ∀ t ∈ Ico 0 T, IsKahler (w t) := by
  intro t ht
  refine (isKahler_iff_posDef _).mpr fun e z hz ↦ ?_
  let S := ↥(Ico (0 : ℝ) T)
  let M : S → Matrix (Fin n) (Fin n) ℂ := fun s ↦ metricMatrix (w s) e z
  have hm : Continuous M := (hw e).continuousOn.comp_continuous
    (continuous_subtype_val.prodMk continuous_const) fun s ↦ ⟨s.property, hz⟩
  let r : S → ℝ := fun s ↦ n.factorial * (M s).det.re / Ω.density e z
  have hr : Continuous r :=
    (continuous_const.mul (Complex.continuous_re.comp hm.matrix_det)).div_const _
  have hl : Continuous (fun s ↦ Real.log (r s)) :=
    (hc e z hz).comp_continuous continuous_subtype_val fun s ↦ s.property
  let P : Set S := {s | (M s).PosDef}
  have hopen : IsOpen P := by
    let U := ↥(Metric.sphere (0 : V(n)) 1)
    let F : S × U → ℝ := fun p ↦ 2 * (star p.2.val ⬝ᵥ (M p.1 *ᵥ p.2.val)).re
    have hv : Continuous (fun p : S × U ↦ p.2.val) := continuous_subtype_val.comp continuous_snd
    have hF : Continuous F := continuous_const.mul (Complex.continuous_re.comp
      (hv.star.dotProduct ((hm.comp continuous_fst).matrix_mulVec hv)))
    have he : P = {s : S | ∀ v : U, 0 < F (s,v)} := by
      ext s
      change (metricMatrix (w s) e z).PosDef ↔ ∀ v : U, 0 < F (s,v)
      rw [← positive_iff_posDef (metricMatrix_isHermitian _ _ hz) (metricMatrix_eval _ _ hz),
        positive_iff_sphere]
      simp only [metricMatrix_eval _ _ hz, mulVec_smul, dotProduct_smul, smul_eq_mul,
        Complex.I_mul_im]
      rfl
    rw [he]
    exact isOpen_forall_compact (isOpen_lt continuous_const hF)
  have hclosed : IsClosed P := by
    have he : P = {s | (M s).PosSemidef} ∩ {s | Real.exp (Real.log (r s)) = r s} := by
      ext s
      constructor
      · intro hs
        have hpos : (M s).PosDef := hs
        exact ⟨hpos.posSemidef, Real.exp_log (div_pos (mul_pos (factorial_pos_real n)
          (Complex.pos_iff.mp hpos.det_pos).1) (Ω.positive e z hz))⟩
      · rintro ⟨hs,heq⟩
        have hn : r s ≠ 0 := heq ▸ (Real.exp_pos _).ne'
        have hd : (M s).det ≠ 0 := by
          intro hd
          apply hn
          simp [r,hd]
        exact hs.posDef_iff_mulVec_injective.mpr (mulVec_injective_iff_isUnit.mpr
          ((M s).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)))
    rw [he]
    exact (isClosed_setOfPred_posSemidef.preimage hm).inter
      (isClosed_eq (Real.continuous_exp.comp hl) hr)
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ico
  have hu := IsClopen.eq_univ (s := P) ⟨hclosed,hopen⟩
    ⟨⟨0, le_rfl, ht.1.trans_lt ht.2⟩, metricMatrix_posDef h₀ e hz⟩
  refine ⟨metricMatrix (w t) e z, ?_, metricMatrix_eval _ _ hz⟩
  exact show (⟨t,ht⟩ : S) ∈ P by rw [hu]; exact mem_univ _

/-- A real-valued solution in charts suffices for geometric existence on the
same interval. Jointly smooth coefficients and positivity on the full
interval are both consequences of the scalar Cauchy problem. -/
theorem exists_flow_iff_scalar_log (h₀ : IsKahler w₀) (hT : 0 < T) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) :
    (∃ w, IsKahlerRicciFlow w₀ w T) ↔
      ∃ f : X × ℝ → ℝ, SmoothScalarFamily (n := n) f T ∧
        (∀ x, f (x,0) = 0) ∧ ∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target →
          HasDerivWithinAt (fun s ↦ f (e.val.symm z,s))
            (Real.log ((n.factorial : ℝ) *
              (metricMatrix w₀ e z + t • metricMatrix χ e z +
                leviMatrix (fderiv ℝ (fderiv ℝ (fun y ↦ f (e.val.symm y,t))) z)).det.re /
              Ω.density e z)) (Ico 0 T) t := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨φ,hf,hzero,hφ⟩ :=
      (kahlerRicciFlow_iff_potential hw.1 hw.2.2.choose Ω hχ hT).mp hw
    refine ⟨fun p ↦ φ p.2 p.1, hf, ?_, ?_⟩
    · intro x
      exact congrArg (fun u : FunR ↦ u x) hzero
    intro t ht e z hz
    have hd := (hφ t ht).2.2 (e.val.symm z)
    rw [kahlerLog_chart (hφ t ht).2.1 Ω e hz, metricMatrix_add, metricMatrix_add,
      metricMatrix_smul, metricMatrix_ddC _ e hz] at hd
    exact hd
  rintro ⟨f,hf,hzero,hf'⟩
  let φ : ℝ → FunR := fun t ↦ if ht : t ∈ Ico 0 T
    then ⟨fun x ↦ f (x,t), hf.contMDiff_slice ht⟩ else 0
  have he (t : ℝ) (ht : t ∈ Ico 0 T) (x : X) : φ t x = f (x,t) := by
    have hi : φ t = ⟨fun a ↦ f (a,t), hf.contMDiff_slice ht⟩ := dite_eq_left ht
    exact congrArg (fun u : FunR ↦ u x) hi
  have hφ : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T := by
    intro e t z ht hz
    obtain ⟨G,hG,hh⟩ := hf e t z ht hz
    refine ⟨G,hG,?_⟩
    filter_upwards [hh,self_mem_nhdsWithin] with p hp hp'
    exact (he p.1 hp'.1 _).trans hp
  have h0 : φ 0 = 0 := by
    ext x
    exact (he _ ⟨le_rfl,hT⟩ x).trans (hzero x)
  let w := fun t ↦ w₀ + t • χ + ddC n X (φ t)
  have hw : SmoothMetricFamily w T := smoothMetricFamily_of_potential w₀ χ hφ
  have hi : IsKahler (w 0) := by simpa [w,h0] using h₀
  have hd (t : ℝ) (ht : t ∈ Ico 0 T) (e : Chart n X) (z : V(n)) (hz : z ∈ e.val.target) :
      HasDerivWithinAt (fun s ↦ f (e.val.symm z,s))
        (Real.log ((n.factorial : ℝ) * (metricMatrix (w t) e z).det.re /
          Ω.density e z)) (Ico 0 T) t := by
    have he' : ⇑(φ t) ∘ e.val.symm = fun y ↦ f (e.val.symm y,t) :=
      funext fun y ↦ he t ht _
    dsimp only [w]
    rw [metricMatrix_add, metricMatrix_add, metricMatrix_smul, metricMatrix_ddC _ e hz, he']
    exact hf' t ht e z hz
  have hp : ∀ t ∈ Ico 0 T, IsKahler (w t) := by
    apply hw.isKahler_of_continuous_logdet hi Ω
    intro e z hz
    apply ((hf.contDiffOn_time (e.val.symm z)).continuousOn_derivWithin
      (uniqueDiffOn_Ico 0 T) (by simp)).congr
    intro t ht
    exact ((hd t ht e z hz).derivWithin (uniqueDiffOn_Ico 0 T t ht)).symm
  refine ⟨w,(kahlerRicciFlow_iff_potential hw hp Ω hχ hT).mpr ⟨φ,hφ,h0,?_⟩⟩
  intro t ht
  refine ⟨rfl,hp t ht,?_⟩
  intro x
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hd' := hd t ht e _ hz
  rw [← kahlerLog_chart (hp t ht) Ω e hz, e.val.left_inv hx] at hd'
  apply hd'.congr_of_eventuallyEq_of_mem _ ht
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact he s hs x

/-- Taking the initial volume as reference eliminates the background
data. The remaining short-time question is a scalar equation with the
initial and Ricci matrices as coefficients. -/
theorem flowTime_pos_iff_scalar_log (h₀ : IsKahler w₀) :
    0 < flowTime w₀ ↔ ∃ T : ℝ, 0 < T ∧
      ∃ f : X × ℝ → ℝ, SmoothScalarFamily (n := n) f T ∧
        (∀ x, f (x,0) = 0) ∧ ∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target →
          HasDerivWithinAt (fun s ↦ f (e.val.symm z,s))
            (Real.log ((metricMatrix w₀ e z - t • metricMatrix (ricciForm w₀ h₀) e z +
                leviMatrix (fderiv ℝ (fderiv ℝ (fun y ↦ f (e.val.symm y,t))) z)).det.re /
              (metricMatrix w₀ e z).det.re)) (Ico 0 T) t := by
  rw [flowTime_pos_iff]
  apply exists_congr
  intro T
  apply and_congr_right
  intro hT
  have hχ : ricciVolume (kahlerVolume w₀ h₀) = -(-ricciForm w₀ h₀) :=
    (neg_neg (ricciForm w₀ h₀)).symm
  rw [exists_flow_iff_scalar_log h₀ hT _ hχ]
  apply exists_congr
  intro f
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  refine forall_congr' fun t ↦ forall_congr' fun _ ↦ forall_congr' fun e ↦
    forall_congr' fun z ↦ forall_congr' fun hz ↦ ?_
  have hm : metricMatrix (-ricciForm w₀ h₀) e z = -metricMatrix (ricciForm w₀ h₀) e z := by
    rw [← neg_one_smul ℝ (ricciForm w₀ h₀), metricMatrix_smul, neg_one_smul]
  rw [kahlerVolume_apply h₀ e hz, mul_div_mul_left _ _ (factorial_pos_real n).ne',
    hm, smul_neg, sub_eq_add_neg]

end KAWA
