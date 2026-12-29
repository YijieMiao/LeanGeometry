module

public import RMultiplicity
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # The regular part in terms of local holomorphic parametrizations

A patch has an inverse defined holomorphically near the image, as for a
coordinate projection in adapted coordinates. No resolution occurs here.
-/

public section
noncomputable section
namespace KAWA.CT
open MeasureTheory DifferentialGeometry Set Filter IsManifold
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.Measure
open scoped Topology Manifold ContDiff
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {m n : ℕ} {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) Y] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ,Fin m → ℂ) ω Y] [IsManifold 𝓘(ℂ,Fin n → ℂ) ω X]
local notation "P" => (Fin m → ℂ)
local notation "Q" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin m)
local notation "J" => realEuclideanModel m
local notation "e" => euclideanModelEquiv m
local notation "F" => C^ω⟮𝓘(ℂ,P), Y; 𝓘(ℂ,Q), X⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure J Y (realMetric h)
local notation "ν" => modelHaar («E» := E)

/-- Local complex submanifold chart. Points of V within W are exactly the
image of the parameter domain, where r is a holomorphic left inverse. -/
structure RegularPatch (m : ℕ) (V : Set X) where
  U : Set (Fin m → ℂ)
  W : Set X
  g : (Fin m → ℂ) → X
  r : X → (Fin m → ℂ)
  open_U : IsOpen U
  open_W : IsOpen W
  image : g '' U = V ∩ W
  inverse : LeftInvOn r g U
  hol : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ,Fin m → ℂ) 𝓘(ℂ,Q) g z
  proj : ∀ x ∈ W, MDifferentiableAt 𝓘(ℂ,Q) 𝓘(ℂ,Fin m → ℂ) r x

/-- Regular part of complex dimension m in the parametrization convention. -/
@[expose] def regularPart (m : ℕ) (V : Set X) : Set X :=
  V ∩ ⋃ p : RegularPatch (n := n) m V, p.W

variable {V : Set X}

omit [IsManifold 𝓘(ℂ,Q) ω X] in
theorem patch_mem (p : RegularPatch (n := n) m V) {z : P} (hz : z ∈ p.U) :
    p.g z ∈ regularPart (n := n) m V ∧ p.g z ∈ p.W := by
  have h : p.g z ∈ V ∩ p.W := p.image ▸ mem_image_of_mem _ hz
  exact ⟨⟨h.1,mem_iUnion.mpr ⟨p,h.2⟩⟩,h.2⟩

omit [IsManifold 𝓘(ℂ,Q) ω X] in
theorem patch_immersion (p : RegularPatch (n := n) m V) {z : P} (hz : z ∈ p.U) :
    Function.Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) p.g z) := by
  have he : p.r ∘ p.g =ᶠ[𝓝 z] id :=
    (p.open_U.eventually_mem hz).mono fun _ hw ↦ p.inverse hw
  have hm := mfderiv_comp z (p.proj _ (patch_mem p hz).2) (p.hol z hz)
  rw [he.mfderiv_eq,mfderiv_id] at hm
  intro v w hv
  have hvw := congrArg (mfderiv 𝓘(ℂ,Q) 𝓘(ℂ,P) p.r (p.g z)) hv
  change ((mfderiv 𝓘(ℂ,Q) 𝓘(ℂ,P) p.r (p.g z)).comp
    (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) p.g z)) v =
    ((mfderiv 𝓘(ℂ,Q) 𝓘(ℂ,P) p.r (p.g z)).comp
    (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) p.g z)) w at hvw
  rw [← hm] at hvw
  exact hvw

/-- Countable charts with a Borel partition of their parameter domains.
The disjointness is in the actual ambient space. -/
@[expose] def PartitionsRegular {ι : Type*}
    (p : ι → RegularPatch (n := n) m V) (s : ι → Set E) : Prop :=
  (∀ i, @MeasurableSet E (borel E) (s i)) ∧
  (∀ i, MapsTo (e).symm (s i) (p i).U) ∧
  Pairwise (Function.onFun Disjoint (fun i ↦ ((p i).g ∘ (e).symm) '' s i)) ∧
  (⋃ i, ((p i).g ∘ (e).symm) '' s i) = regularPart (n := n) m V

end KAWA.CT
