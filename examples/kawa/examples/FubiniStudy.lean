module

public import SpaceForm
public import ProjectiveTopology

/-! # The Fubini–Study metric on the complex projective line -/

public section
noncomputable section
namespace KAWA.Sphere

local notation "V" => (Fin 1 → ℂ)
local notation "P" => OnePoint ℂ

/-- The curvature construction descends on the entire sphere. Its local
Kähler potential in both standard coordinates is verified below. -/
@[expose] def fubiniStudy : ↥(closedForms 1 P) := ((1 : ℝ)/2) • ricciVolume fsVolume

private theorem fs_spec :
    (∀ (e : Chart 1 P) z, z ∈ e.val.target →
      fubiniStudy.val e z = localDDC (fun y : V ↦ Real.log (1 + ‖y 0‖ ^ 2)) z) ∧
    (∀ (e : Chart 1 P) z, z ∈ e.val.target →
      metricMatrix fubiniStudy e z 0 0 = (fsVolume.density e z : ℂ)) ∧
    ∃ h : IsKahler fubiniStudy, kahlerVolume fubiniStudy h = fsVolume ∧
      ricciForm fubiniStudy h = (2 : ℝ) • fubiniStudy := by
  simpa only [one_mul,one_smul,mul_one,fubiniStudy] using
    curve_space_form 1 (by simp) fsVolume (fun _ _ _ ↦ by positivity) (fun _ _ _ ↦ by simp [fsVolume])

theorem fubiniStudy_local (e : Chart 1 P) (z : V) :
    fubiniStudy.val e z = localDDC (fun y : V ↦ Real.log (1 + ‖y 0‖ ^ 2)) z :=
  fs_spec.1 e z ((target_eq e).symm ▸ Set.mem_univ z)

theorem fubiniStudy_coefficient (e : Chart 1 P) (z : V) :
    metricMatrix fubiniStudy e z 0 0 = (((1 + ‖z 0‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) :=
  fs_spec.2.1 e z ((target_eq e).symm ▸ Set.mem_univ z)

theorem fubiniStudy_kahler : IsKahler fubiniStudy := fs_spec.2.2.choose

theorem fubiniStudy_density : kahlerVolume fubiniStudy fubiniStudy_kahler = fsVolume :=
  fs_spec.2.2.choose_spec.1

theorem fubiniStudy_ricci : ricciForm fubiniStudy fubiniStudy_kahler = (2 : ℝ) • fubiniStudy :=
  fs_spec.2.2.choose_spec.2

end KAWA.Sphere
