import Schauder.Geometry.Link.Jacobi.LinkJacobi

/-!
# Minimal spherical links

The spherical second fundamental form takes values in the normal fiber
inside the sphere. Its tangent trace vanishes precisely when the link is
minimal in the sphere. Use the projected ambient coordinate frame for
the trace, as in the link Jacobi operator.
-/

namespace Schauder

open scoped BigOperators

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The unnormalized tangent trace of the spherical second fundamental
form at a chart point. The projected ambient coordinate vectors form
a Parseval frame, so this is the trace in an orthonormal tangent frame. -/
def linkMeanCurvatureTrace (A : LinkAtlas l Γ) (i : Fin A.count)
    (p : (A.param i).source) : Vec d :=
  ∑ a : Fin d, linkSecondFormFrame A i p a a

/-- A nonempty link with the given atlas lies in the unit sphere and is
minimal there. Compactness and smooth regular parametrizations are
already part of `LinkAtlas`. -/
def is_minimal_spherical_link (A : LinkAtlas l Γ) : Prop :=
  Γ.Nonempty ∧
    Γ ⊆ Metric.sphere (0 : Vec d) 1 ∧
    ∀ (i : Fin A.count) (p : (A.param i).source),
      linkMeanCurvatureTrace A i p = 0

end

end Schauder
