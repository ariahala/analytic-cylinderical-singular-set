import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Schauder.MinimalFixedEstimate

/-!
# Coordinates for nearby centered cylinders

These are the spherical normal-graph and spine-rotation formulas of the manuscript,
equations `comparison-cylinder-coordinates`, `link-parameter-normalization`, and
`spine-rotation`. Points are written as transverse and axial coordinate pairs.
Both factors have their Euclidean inner products.
-/

namespace Schauder.Analyticity

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)}

/-- The deformed spherical link direction Θ = (θ + v)/|θ + v|. -/
def linkDirection (v : NormalSection Γ) (θ : Γ) : Vec d :=
  let u := θ.val + (v θ).val
  ‖u‖⁻¹ • u

/-- The transverse cone over the spherical normal graph, including the vertex. -/
def deformedCone (v : NormalSection Γ) : Set (Vec d) :=
  radialCone (Set.range (linkDirection v))

/-- In the manuscript's isometric coordinates V₁ = E₁, the angular L² projection
of the spherical graph height is exactly b. Its chart jet is represented using
the same volume density as the Jacobi eigenspaces. -/
def normalizedLinkParameter (A : LinkAtlas l Γ) (k : ℕ)
    (v : SmoothNormalSection A) (b : ↥(linkDegreeOneSubspace A k)) : Prop :=
  ∃ w : LinkJetL2 A 0,
    (∀ t : LinkJetIndex A 0, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (w t) p = weightedJetComponent A v t p) ∧
    w - b.val ∈ (linkDegreeOneSubspace A k)ᗮ

/-- The symmetric block (I + MMᵀ)⁻¹ᐟ², by spectral calculus on the strictly
positive Gram matrix. All matrices use the standard orthonormal coordinates. -/
private def gramInvSqrt (M : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.isHermitian_one.add (Matrix.isHermitian_mul_conjTranspose_self M)).cfc
    (fun t : ℝ => (Real.sqrt t)⁻¹)

/-- The canonical rotation taking the standard spine to the graph of the tilt L. -/
def spineRotation (L : Vec n →L[ℝ] Vec d) (p : Vec d × Vec n) : Vec d × Vec n :=
  let M := Matrix.toEuclideanLin.symm L.toLinearMap
  let N := M.conjTranspose.toEuclideanLin
  let u := (gramInvSqrt M).toEuclideanLin p.1
  let v := (gramInvSqrt M.conjTranspose).toEuclideanLin p.2
  (u + L v, v - N u)

/-- Transpose of the orthogonal block matrix in `spineRotation`. To obtain
aligned coordinates, first subtract the center and then apply this map. -/
def inverseSpineRotation (L : Vec n →L[ℝ] Vec d) (p : Vec d × Vec n) : Vec d × Vec n :=
  let M := Matrix.toEuclideanLin.symm L.toLinearMap
  let N := M.conjTranspose.toEuclideanLin
  ((gramInvSqrt M).toEuclideanLin (p.1 - L p.2),
    (gramInvSqrt M.conjTranspose).toEuclideanLin (N p.1 + p.2))

/-- The embedded centered cylinder R_L(C_b⁽⁰⁾ × ℝⁿ) corresponding to the
spherical graph height v = v_b and the spine tilt L. -/
def centeredCylinder (L : Vec n →L[ℝ] Vec d) (v : NormalSection Γ) :
    Set (Vec d × Vec n) :=
  spineRotation L '' ((deformedCone v) ×ˢ (Set.univ : Set (Vec n)))

end

end Schauder.Analyticity
