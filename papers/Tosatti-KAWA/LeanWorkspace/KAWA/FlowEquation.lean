module

public import LeanWorkspace.KAWA.PrimitiveForms
public import LeanWorkspace.KAWA.FirstChern
public import LeanWorkspace.KAWA.SmoothFamily
import Mathlib.Tactic.Abel

/-!
# Time integration of the Kähler–Ricci equation in holomorphic coordinates

The unknown is a path of actual global closed forms. At zero the derivative
is taken from within [0,T). We work in the log determinant presentation of
Ricci curvature. The time derivative uses the fixed chart, including all its
alternating form coefficients.
-/

public section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
variable [IsManifold 𝓘(ℂ, V(n)) ω X]
variable [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯
variable {T : ℝ} {w : ℝ → ↥(closedForms n X)} {w₀ χ : ↥(closedForms n X)}

/-- The geometric initial value problem. There is no potential in the data. -/
@[expose] def IsKahlerRicciFlow (w₀ : ↥(closedForms n X)) (w : ℝ → ↥(closedForms n X))
    (T : ℝ) : Prop :=
  SmoothMetricFamily w T ∧ w 0 = w₀ ∧
    ∃ hp : ∀ t ∈ Ico 0 T, IsKahler (w t),
      ∀ t (ht : t ∈ Ico 0 T), ∀ (e : Chart n X) z, z ∈ e.val.target →
        HasDerivWithinAt (fun s ↦ (w s).val e z)
          (-(ricciForm (w t) (hp t ht)).val e z) (Ico 0 T) t

theorem kahlerLog_smooth (hp : ∀ t ∈ Ico 0 T, IsKahler (w t)) (Ω : PositiveVolume n X)
    (t : ℝ) (ht : t ∈ Ico 0 T) :
    ContMDiff 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (kahlerLog (w t) Ω) := by
  rw [kahlerLog_eq (hp t ht) Ω]
  exact ContMDiffMap.contMDiff _

variable (hw : SmoothMetricFamily w T) (hp : ∀ t ∈ Ico 0 T, IsKahler (w t))
    (Ω : PositiveVolume n X)

/-- The actual integral with the initial value fixed to zero. -/
@[expose] noncomputable def flowPotential (t : ℝ) : FunR :=
  spatialPrimitive (f := fun p ↦ kahlerLog (w p.2) Ω p.1)
    (kahlerLog_smooth hp Ω) (hw.continuousOn_iteratedFDeriv_kahlerLog hp Ω) t

theorem flowPotential_apply {t : ℝ} (ht : t ∈ Ico 0 T) (x : X) :
    flowPotential hw hp Ω t x = ∫ s in (0 : ℝ)..t, kahlerLog (w s) Ω x :=
  spatialPrimitive_apply (f := fun p ↦ kahlerLog (w p.2) Ω p.1)
    (kahlerLog_smooth hp Ω) (hw.continuousOn_iteratedFDeriv_kahlerLog hp Ω) t ht x

theorem flowPotential_zero (hT : 0 < T) : flowPotential hw hp Ω 0 = 0 := by
  ext x
  rw [flowPotential_apply hw hp Ω ⟨le_rfl, hT⟩, intervalIntegral.integral_same]
  rfl

theorem flowPotential_ddC {t : ℝ} (ht : t ∈ Ico 0 T)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) :
    (ddC n X (flowPotential hw hp Ω t)).val e z =
      ∫ s in (0 : ℝ)..t, localDDC (kahlerLog (w s) Ω ∘ e.val.symm) z :=
  spatialPrimitive_ddC (f := fun p ↦ kahlerLog (w p.2) Ω p.1)
    (kahlerLog_smooth hp Ω) (hw.continuousOn_iteratedFDeriv_kahlerLog hp Ω) t ht e z hz

theorem kahlerLog_localDDC (hχ : ricciVolume Ω = -χ) {t : ℝ} (ht : t ∈ Ico 0 T)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) :
    localDDC (kahlerLog (w t) Ω ∘ e.val.symm) z =
      -(ricciForm (w t) (hp t ht)).val e z - χ.val e z := by
  rw [kahlerLog_eq (hp t ht) Ω]
  unfold localDDC
  rw [← ddC_apply _ e hz, ← ricciVolume_sub, hχ]
  change -χ.val e z - (ricciForm (w t) (hp t ht)).val e z = _
  abel

theorem flow_equation_iff_integral (hχ : ricciVolume Ω = -χ) (hT : 0 < T) :
    (w 0 = w₀ ∧ ∀ t (ht : t ∈ Ico 0 T), ∀ (e : Chart n X) z, z ∈ e.val.target →
      HasDerivWithinAt (fun s ↦ (w s).val e z)
        (-(ricciForm (w t) (hp t ht)).val e z) (Ico 0 T) t) ↔
    ∀ t ∈ Ico 0 T, w t = w₀ + t • χ + ddC n X (flowPotential hw hp Ω t) := by
  have hc := localDDC_continuous_time (f := fun p ↦ kahlerLog (w p.2) Ω p.1)
    (kahlerLog_smooth hp Ω) (hw.continuousOn_iteratedFDeriv_kahlerLog hp Ω)
  have aux (e : Chart n X) (z : V(n)) (hz : z ∈ e.val.target) :=
    hasDerivWithinAt_ico_iff (fun s ↦ (w s).val e z - s • χ.val e z)
      (fun s ↦ localDDC (kahlerLog (w s) Ω ∘ e.val.symm) z) (hc e hz)
  have hlin (t : ℝ) (e : Chart n X) (z : V(n)) :
      HasDerivWithinAt (fun s : ℝ ↦ s • χ.val e z) (χ.val e z) (Ico 0 T) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).hasDerivWithinAt (s := Ico 0 T)).smul_const
      (χ.val e z)
  constructor
  · rintro ⟨h0, hd⟩ t ht
    apply closedForm_ext
    intro e z hz
    have hu := (aux e z hz).mp (by
      intro s hs
      rw [kahlerLog_localDDC hp Ω hχ hs e hz]
      exact (hd s hs e z hz).sub (hlin s e z)) t ht
    change (w t).val e z = w₀.val e z + t • χ.val e z + (ddC n X (flowPotential hw hp Ω t)).val e z
    rw [flowPotential_ddC hw hp Ω ht e hz, ← hu, h0, zero_smul]
    abel
  · intro hu
    have h0 := hu 0 ⟨le_rfl, hT⟩
    rw [zero_smul, add_zero, flowPotential_zero hw hp Ω hT, map_zero, add_zero] at h0
    refine ⟨h0, ?_⟩
    intro t ht e z hz
    have hd := (aux e z hz).mpr (by
      intro s hs
      rw [← flowPotential_ddC hw hp Ω hs e hz, h0, hu s hs, zero_smul]
      change w₀.val e z + s • χ.val e z + (ddC n X (flowPotential hw hp Ω s)).val e z -
        s • χ.val e z - (w₀.val e z - 0) = _
      abel) t ht
    rw [kahlerLog_localDDC hp Ω hχ ht e hz] at hd
    have h := hd.fun_add (hlin t e z)
    simpa only [sub_add_cancel] using h

end KAWA
