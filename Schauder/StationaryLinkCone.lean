import Schauder.Geometry.Link.Charts.LinkCone

/-!
# Multiplicity-one stationarity of radial link cones

At a positive-radius point of the cone over a unit spherical link, the
tangent space splits into the radial line and the link tangent space.
The first variation integrates the trace of the derivative of an ambient
test field on these directions, using the cone volume density.
-/

namespace Schauder

open MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- First variation of the multiplicity-one cone over a unit spherical link.
The radial direction is `θ`, and the projected ambient coordinate vectors
form a Parseval frame for the remaining tangent directions. The disjoint
integration cells count each link point once. -/
def linkConeFirstVariation (A : LinkAtlas l Γ) (X : Vec d → Vec d) : ℝ :=
  ∑ i : Fin A.count,
    ∫ p in A.integrationCell i,
      Real.sqrt (linkChartMetric (A.param i) p).det *
        (∫ r in Set.Ioi (0 : ℝ),
          let θ := (A.param i) p
          let DX := fderiv ℝ X (r • θ.val)
          r ^ l * (⟪DX θ.val, θ.val⟫_ℝ +
            ∑ a : Fin d,
              let e := (projectedTangentCoord θ a).val
              ⟪DX e, e⟫_ℝ))

/-- The cone over a unit spherical link is stationary with multiplicity one
if its first variation vanishes for every compactly supported `C¹` ambient
vector field. The sphere condition is supplied by the minimal-link predicate
in the standing model. -/
def is_stationary_link_cone (A : LinkAtlas l Γ) : Prop :=
  ∀ X : Vec d → Vec d,
    ContDiff ℝ 1 X → HasCompactSupport X → linkConeFirstVariation A X = 0

/-- The geometric standing assumptions for the minimal-cone model: a
compact minimal spherical link, a multiplicity-one stationary radial cone,
and an isolated singularity at its vertex. The atlas supplies compactness
and fixes the link dimension `l`, so the cone dimension is `l + 1`. -/
def is_minimal_cone_link (A : LinkAtlas l Γ) : Prop :=
  is_minimal_spherical_link A ∧
    is_stationary_link_cone A ∧
    has_isolated_cone_vertex l Γ

end

end Schauder
