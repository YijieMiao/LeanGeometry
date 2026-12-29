module

public import EYau
public import EPullNef
public import RNull
public import RNef

/-! # A strict current on a given resolution

Collins and Tosatti, Kähler currents and null loci, §3 (pp. 12–13),
in the compact Kähler setting of KAWA. The resolution is supplied.
The point outside the null locus may itself be singular on the variety.
-/

public section
noncomputable section
namespace KAWA.CT
open Set KAWA.Yau KAWA.Mass
open scoped ContDiff Manifold
set_option maxHeartbeats 1900000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {m n : ℕ} {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) Y] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  [T2Space Y] [CompactSpace Y] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)} {b : ↥(closedForms m Y)}
local notation "P" => (Fin m → ℂ)
local notation "Q" => (Fin n → ℂ)
local notation "F" => C^ω⟮𝓘(ℂ,P), Y; 𝓘(ℂ,Q), X⟯

/-- Any positive-dimensional irreducible variety meeting the complement
of the numerical null locus has positive top integral and a strict
current in the pulled-back class. The numerator uses the original
regular-part integral, even for a singular variety. -/
theorem strict_on_resolution [PreconnectedSpace Y] [NeZero m]
    (hp : IsKahler p) (hb : IsKahler b) {V : Set X} {D : Set Y} {r : X → Y}
    {f : F} (h : OverRegular V f D r) (ha : IsNef n X (classOf n X α))
    (hi : IsIrreducibleAnalyticSubvariety Q V) (ho : (regularPart (n := n) m V).Nonempty)
    {x : X} (hx : x ∈ V) (hout : x ∉ integralNull α) :
    let M := mixedPowerIntegral hb (holomorphicPull f α) (Finset.univ.erase (0 : Fin m))
    let t := regularIntegral m V α / ((m : ℝ) * M)
    0 < regularIntegral m V α ∧ 0 < M ∧ 0 < t ∧ HasGlobalPotential hb (holomorphicPull f α) t := by
  let : ConnectedSpace Y := ⟨⟨r x⟩⟩
  have hne : regularIntegral m V α ≠ 0 := fun h0 ↦ hout ⟨m,V,NeZero.pos m,hi,ho,hx,h0⟩
  have ht := lt_of_le_of_ne (regularIntegral_nef_nonnegative hp hb h ha) (Ne.symm hne)
  refine ⟨ht,?_⟩
  rw [integral_on_resolution hb α h] at ht ⊢
  exact KAWA.Elliptic.ratio_potential hb (holomorphicPull_nef hb f ha) ht

end KAWA.CT
