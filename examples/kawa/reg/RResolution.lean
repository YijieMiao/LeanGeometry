module

public import RRegular

/-! # Using a modification over the regular locus

A map and its inverse along the regular part supply only geometric
properties. There is no integral identity or measure comparison in them.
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

variable [T2Space Y] [CompactSpace Y]

/-- Geometric data of a supplied resolution, allowing a compact Kähler
domain. The inverse is tested on the submanifold charts, with no ambient
extension required. -/
structure OverRegular (V : Set X) (f : F) (D : Set Y) (r : X → Y) : Prop where
  image : range f = V
  exceptional : IsAnalyticSubvariety P D
  proper_set : D ≠ univ
  forward : MapsTo f Dᶜ (regularPart (n := n) m V)
  backward : MapsTo r (regularPart (n := n) m V) Dᶜ
  left : LeftInvOn r f Dᶜ
  right : RightInvOn r f (regularPart (n := n) m V)
  inverse_hol : ∀ (p : RegularPatch (n := n) m V) z, z ∈ p.U →
    MDifferentiableAt 𝓘(ℂ,P) 𝓘(ℂ,P) (r ∘ p.g) z

variable {V : Set X} {D : Set Y} {r : X → Y}

omit [IsManifold 𝓘(ℂ,Q) ω X] in
theorem immersion_off_exceptional {f : F} (h : OverRegular V f D r) {y : Y} (hy : y ∉ D) :
    Function.Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f y) := by
  have hy' := h.forward hy
  obtain ⟨p,hp⟩ := mem_iUnion.mp hy'.2
  have him : f y ∈ p.g '' p.U := by rw [p.image]; exact ⟨hy'.1,hp⟩
  obtain ⟨z,hz,he⟩ := him
  have hz' : p.r (f y) ∈ p.U := by rw [← he,p.inverse hz]; exact hz
  let q := (r ∘ p.g) ∘ p.r
  have hd : MDifferentiableAt 𝓘(ℂ,Q) 𝓘(ℂ,P) q (f y) :=
    (h.inverse_hol p _ hz').comp _ (p.proj _ hp)
  have heq : q ∘ f =ᶠ[𝓝 y] id := by
    filter_upwards [h.exceptional.1.isOpen_compl.mem_nhds hy,
      (p.open_W.preimage f.contMDiff.continuous).mem_nhds hp] with w hw hw'
    have hh : f w ∈ p.g '' p.U := by rw [p.image]; exact ⟨(h.forward hw).1,hw'⟩
    obtain ⟨v,hv,hv'⟩ := hh
    have he' : p.g (p.r (f w)) = f w := by rw [← hv',p.inverse hv]
    exact (congrArg r he').trans (h.left hw)
  have hm := mfderiv_comp y hd ((f.contMDiff y).mdifferentiableAt (by simp))
  rw [heq.mfderiv_eq,mfderiv_id] at hm
  intro v w hv
  have hvw := congrArg (mfderiv 𝓘(ℂ,Q) 𝓘(ℂ,P) q (f y)) hv
  change ((mfderiv 𝓘(ℂ,Q) 𝓘(ℂ,P) q (f y)).comp
    (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f y)) v =
    ((mfderiv 𝓘(ℂ,Q) 𝓘(ℂ,P) q (f y)).comp
    (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f y)) w at hvw
  rw [← hm] at hvw
  exact hvw

variable [PreconnectedSpace Y] {b : ↥(closedForms m Y)}

/-- In particular the signed series is absolutely convergent. All chart
choices and the representative can vary, with the same resolution. -/
theorem regular_comparison (hb : IsKahler b) (α : ↥(closedForms n X))
    {f : F} (h : OverRegular V f D r) {ι : Type*} [Countable ι]
    {p : ι → RegularPatch (n := n) m V} {s : ι → Set E} (hp : PartitionsRegular p s) :
    (∀ i, IntegrableOn (paramTop α (p i).g) (s i) ν) ∧
    Summable (fun i ↦ ∫ z in s i, ‖paramTop α (p i).g z‖ ∂ν) ∧
    Summable (fun i ↦ ∫ z in s i, paramTop α (p i).g z ∂ν) ∧
    chartTotal α (fun i ↦ (p i).g) s = topPowerIntegral hb (holomorphicPull f α) := by
  let l (i : ι) (_ : Fin 1) := r ∘ (p i).g
  have inv (i : ι) {z : E} (hz : z ∈ s i) :
      f (r ((p i).g ((e).symm z))) = (p i).g ((e).symm z) :=
    h.right (patch_mem (p i) (hp.2.1 i hz)).1
  have hl (i : ι) (j : Fin 1) : ParameterLift f (p i).g (s i) (l i j) := by
    constructor
    · intro z hz w hw hzw
      have he := (inv i hz).symm.trans ((congrArg f hzw).trans (inv i hw))
      exact (e).symm.injective ((p i).inverse.injOn (hp.2.1 i hz) (hp.2.1 i hw) he)
    intro z hz
    have hu := hp.2.1 i hz
    refine ⟨h.inverse_hol _ _ hu, ?_⟩
    filter_upwards [(p i).open_U.mem_nhds hu] with w hw
    exact (h.right (patch_mem (p i) hw).1).symm
  have hd : Pairwise (Function.onFun Disjoint (fun t : ι × Fin 1 ↦
      (l t.1 t.2 ∘ (e).symm) '' (s t.1))) := by
    rintro ⟨i,a⟩ ⟨j,b'⟩ hne
    have hij : i ≠ j := fun he ↦ hne (Prod.ext he (Subsingleton.elim _ _))
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hxy := (inv j hy).symm.trans ((congrArg f he).trans (inv i hx))
    exact disjoint_left.mp (hp.2.2.1 hij) (mem_image_of_mem _ hx) ⟨y,hy,hxy⟩
  have ha (y : Y) (hy : y ∉ D) : ∃ i j, y ∈ (l i j ∘ (e).symm) '' (s i) := by
    have hm := h.forward hy
    rw [← hp.2.2.2] at hm
    obtain ⟨i,z,hz,he⟩ := mem_iUnion.mp hm
    exact ⟨i,0,z,hz,(congrArg r he).trans (h.left hy)⟩
  simpa only [Nat.cast_one,one_mul] using
    degree_comparison hb α f (by decide : 0 < 1) hp.1 l hl hd h.exceptional h.proper_set ha

end KAWA.CT
