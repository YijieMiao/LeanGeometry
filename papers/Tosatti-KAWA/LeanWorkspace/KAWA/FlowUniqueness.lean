module

public import LeanWorkspace.KAWA.MongeAmpere
public import LeanWorkspace.KAWA.PotentialComparison

/-!
# KAWA Theorem 3.4 in the log determinant presentation

Use the initial metric volume for both solutions. The comparison argument
requires positivity only of the two actual solutions, so no cohomological
time bound and no positivity of the intermediate background are needed.
-/

public section
namespace KAWA
open Set
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
variable [IsManifold 𝓘(ℂ, V(n)) ω X]
variable [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯
variable {T : ℝ} {w : ℝ → ↥(closedForms n X)} {w₀ χ : ↥(closedForms n X)}

private theorem potential_for_comparison (hw : IsKahlerRicciFlow w₀ w T)
    (Ω : PositiveVolume n X) (hT : 0 < T) :
    ∃ φ : ℝ → FunR, ContinuousOn (fun p : X × ℝ ↦ φ p.2 p.1) (univ ×ˢ Ico 0 T) ∧
      φ 0 = 0 ∧
      (∀ t ∈ Ico 0 T, w t = w₀ + t • (-ricciVolume Ω) + ddC n X (φ t)) ∧
      (∀ t ∈ Ioo 0 T, IsKahler (w₀ + t • (-ricciVolume Ω) + ddC n X (φ t))) ∧
      ∀ t ∈ Ioo 0 T, ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
        (kahlerLog (w₀ + t • (-ricciVolume Ω) + ddC n X (φ t)) Ω x) (Iio t) t := by
  obtain ⟨hs, h0, hp, hd⟩ := hw
  have he := (flow_equation_iff_integral hs hp Ω (neg_neg (ricciVolume Ω)).symm hT).mp ⟨h0, hd⟩
  refine ⟨_, flowPotential_continuous hs hp Ω, flowPotential_zero hs hp Ω hT, he, ?_, ?_⟩
  · intro t ht
    have hi : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
    rw [← he t hi]
    exact hp t hi
  · intro t ht x
    have hi : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
    rw [← he t hi]
    exact ((flowPotential_deriv hs hp Ω hi x).hasDerivAt
      (Ico_mem_nhds ht.1 ht.2)).hasDerivWithinAt

/-- Same initial form, arbitrary common half-open time interval.
No potential or scalar equation is assumed for either solution. -/
theorem kahlerRicciFlow_unique {v : ℝ → ↥(closedForms n X)} (hw : IsKahlerRicciFlow w₀ w T)
    (hv : IsKahlerRicciFlow w₀ v T) : ∀ t ∈ Ico 0 T, w t = v t := by
  intro t ht
  have hT := ht.1.trans_lt ht.2
  have h0 : IsKahler w₀ := by
    rw [← hw.2.1]
    exact hw.2.2.choose 0 ⟨le_rfl, hT⟩
  let Ω := kahlerVolume w₀ h0
  obtain ⟨φ, hc, hi, he, hp, hd⟩ := potential_for_comparison hw Ω hT
  obtain ⟨ψ, hc', hi', he', hp', hd'⟩ := potential_for_comparison hv Ω hT
  have h := parabolic_potential_unique (B := fun s ↦ w₀ + s • (-ricciVolume Ω))
    (φ := φ) (ψ := ψ) Ω hc hc' (hi.trans hi'.symm) hp hp' hd hd' t ht
  rw [he t ht, he' t ht, h]

end KAWA
