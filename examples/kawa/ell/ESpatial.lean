module

public import LeanGeometry.KahlerRicciFlow.CalabiBackground
import all LeanGeometry.KahlerRicciFlow.CalabiCancellation
import all LeanGeometry.KahlerRicciFlow.CalabiBackground
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# The elliptic Calabi inequality at a fixed Kähler metric

The centered frame calculation here is pointwise. For the elliptic
estimate see Phong, Šešum and Sturm, math/0611794v2, (2.39)–(2.44). Separating
the derivative of the background curvature leaves the variation involving
the Ricci form and its first derivative. All data in this calculation are
spatial.
-/

public section
noncomputable section
namespace KAWA.Elliptic
open Matrix Complex Set
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder Matrix.Norms.Elementwise

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1700000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b g : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Tns" => (Fin n → Mat)

/-- The connection Laplacian is the contracted derivative of the fixed
background curvature minus the covariant derivative of Ricci with its
output index raised. -/
theorem connectionFrameLaplacian_static (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target)
    {P : Mat} (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ) :
    let Q := (metricMatrix g e z)⁻¹
    let R := metricMatrix (ricciForm g hg) e
    connectionFrameLaplacian b g e z P =
      backgroundContraction b g e z -
        (fun k ↦ Q * (wirtinger R z (Pi.single k 1) - R z * chernSymbol g e z k)) := by
  intro Q R
  funext k
  rw [Pi.sub_apply, connectionFrameLaplacian_eq hb hg e hz hP k]
  simp only [smul_sub, Finset.sum_sub_distrib, backgroundContraction]
  rw [contracted_chern_bianchi hg e hz k]

/-- The Ricci variation minus the spatial Laplacian is the explicit
background cross term minus the full dissipation in the chosen frame. -/
theorem complexLaplacian_calabi_static (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target)
    {P : Mat} (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ) :
    let G := metricMatrix g e z
    let Q := G⁻¹
    let R := metricMatrix (ricciForm g hg) e
    let q := Q * R z * Q
    let D := fun k ↦ chernSymbol g e z k - chernSymbol b e z k
    let d := fun k ↦ Q * (R z * chernSymbol g e z k - wirtinger R z (Pi.single k 1))
    let B := backgroundContraction b g e z
    (calabiContraction q Q G D D + calabiContraction Q q G D D +
      calabiContraction Q Q (-R z) D D + calabiContraction Q Q G d D +
      calabiContraction Q Q G D d).re -
      complexLaplacian hg (calabiFunction hb hg) (e.val.symm z) =
      (calabiContraction Q Q G (-B) D + calabiContraction Q Q G D (-B)).re -
        calabiDissipation b g e z P := by
  intro G Q R q D d B
  have hp : G.PosDef := metricMatrix_posDef hg e hz
  let L := connectionFrameLaplacian b g e z P
  have hd : d - L = -B := by
    unfold L
    rw [connectionFrameLaplacian_static hb hg e hz hP]
    funext k
    simp only [Pi.sub_apply, Pi.neg_apply, d, Q, R, G, B, Matrix.mul_sub]
    abel
  have hs : ((-R z,d) : Mat × Tns) - (-R z,L) = (0,-B) := by
    rw [Prod.mk_sub_mk, sub_self, hd]
  rw [complexLaplacian_calabiFunction hb hg e hz hP, spatial_variation hb hg e hz hP,
    time_variation G hp (R z) D d, ← sub_sub, ← map_sub, hs, connection_variation G hp D (-B)]

/-- A pointwise lower bound for the scalar complex Laplacian at any
Kähler metric. The right side is independent of the inverse metric factor. -/
theorem complexLaplacian_calabi_lower (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target) :
    let G := metricMatrix g e z
    let Q := G⁻¹
    let R := metricMatrix (ricciForm g hg) e
    let q := Q * R z * Q
    let D := fun k ↦ chernSymbol g e z k - chernSymbol b e z k
    let d := fun k ↦ Q * (R z * chernSymbol g e z k - wirtinger R z (Pi.single k 1))
    let S := calabiFunction hb hg (e.val.symm z)
    (calabiContraction q Q G D D + calabiContraction Q q G D D +
      calabiContraction Q Q (-R z) D D + calabiContraction Q Q G d D +
      calabiContraction Q Q G D d).re - S - connectionSquare G (backgroundContraction b g e z) ≤
        complexLaplacian hg (calabiFunction hb hg) (e.val.symm z) := by
  intro G Q R q D d S
  have hp : G.PosDef := metricMatrix_posDef hg e hz
  obtain ⟨P,_,hP⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp hp.inv.isStrictlyPositive
  rw [star_eq_conjTranspose] at hP
  have he := complexLaplacian_calabi_static hb hg e hz hP
  have hS : S = connectionSquare G D :=
    (calabiFunction_apply hb hg e hz).trans (calabiEnergy_connection hg e hz)
  have hc := contraction_le G hp D (-backgroundContraction b g e z)
  rw [square_neg, ← hS] at hc
  have hnon := calabiDissipation_nonneg (b := b) hg e hz P
  have hi := he.le.trans ((sub_le_self _ hnon).trans hc)
  rw [sub_sub]
  exact sub_le_comm.mp hi

end KAWA.Elliptic
