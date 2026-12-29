import UniModel
import ProjectiveAtlas
import RiemannDynamics.Uniformization.SphereManifold

/-!
# Agreement of the scalar and singleton-vector charts on the sphere

The two atlases choose an affine chart at finite points and a reciprocal
chart at infinity. Only equality on chart sources is used. The manifold
instances and chart lemmas in the scalar model are from Will (Ziang) Li's
RiemannDynamics project, Uniformization/SphereManifold.lean.
-/

noncomputable section
namespace KAWA.Uni
open Set Filter IsManifold
open scoped Topology Manifold ContDiff
local notation "V" => (Fin 1 → ℂ)
local notation "J" => 𝓘(ℂ,V)
local notation "C" => 𝓘(ℂ)
set_option maxHeartbeats 1100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

local notation "P" => OnePoint ℂ

theorem sphere_compatible : compatible P := by
  intro x y _ hy
  cases x with
  | infty =>
    change y ∈ RiemannDynamics.sphereChartInfty.source at hy
    rw [RiemannDynamics.sphereChartInfty_source] at hy
    change RiemannDynamics.sphereChartInfty y = Sphere.reciprocal.val y 0
    rw [RiemannDynamics.sphereChartInfty_eqOn hy]
    cases y <;> rfl
  | coe w =>
    change y ∈ RiemannDynamics.sphereChartFinite.source at hy
    rw [RiemannDynamics.sphereChartFinite_source] at hy
    change RiemannDynamics.sphereChartFinite y = Sphere.finite.val y 0
    rw [RiemannDynamics.sphereChartFinite_eqOn hy]
    cases y <;> rfl

def sphereEquiv : Diffeomorph J C P P ω := changeModel P sphere_compatible

theorem sphereEquiv_apply (x : P) : sphereEquiv x = x := rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold J ω M]

/-- Transfer a uniformizing biholomorphism of the scalar models into
the singleton-vector atlas used by the Kähler–Ricci flow project. -/
def convertSphere
    (g : letI := scalarCharted M
         Diffeomorph C C M P ω) : Diffeomorph J J M P ω :=
  convertScalar sphere_compatible g

theorem convertSphere_apply
    (g : letI := scalarCharted M
         Diffeomorph C C M P ω) (x : M) :
    letI := scalarCharted M
    convertSphere g x = g x := rfl

theorem convertSphere_symm_apply
    (g : letI := scalarCharted M
         Diffeomorph C C M P ω) (x : P) :
    letI := scalarCharted M
    (convertSphere g).symm x = g.symm x := rfl

theorem convertSphere_nonempty
    (h : letI := scalarCharted M
         Nonempty (Diffeomorph C C M P ω)) :
    Nonempty (Diffeomorph J J M P ω) := by
  obtain ⟨g⟩ := h
  exact ⟨convertSphere g⟩

end KAWA.Uni
