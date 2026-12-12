import Schauder.Geometry.Link.Sobolev.LinkSobolev

/-!
# The Jacobi operator of the spherical link

Compute the normal connection Laplacian and the second fundamental form
potential in the projected ambient coordinate frame. Contracting over this
Parseval frame gives the same trace as contracting over an orthonormal
tangent frame. All chart evaluations are at points of the chart source.
-/

namespace Schauder

open scoped BigOperators InnerProductSpace

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The normal connection Laplacian is the trace of the second covariant
derivative, with no leading minus sign. -/
def linkNormalLaplacianAt (A : LinkAtlas l Γ) (u : SmoothNormalSection A)
    (i : Fin A.count) (p : (A.param i).source) : Vec d :=
  ∑ a : Fin d, linkFrameJet (A.param i) u.val 2 (fun _ => a) p.val

/-- The spherical second fundamental form on two chart coordinate vectors.
Projecting the ambient second derivative onto the spherical normal fiber
removes both its tangential component and its radial component. -/
def linkSecondFormCoord (A : LinkAtlas l Γ) (i : Fin A.count)
    (p : (A.param i).source) (b c : Fin l) : Vec d :=
  let x : Vec l → Γ := A.param i
  let P := (sphericalNormalFiber Γ (x p.val)).orthogonalProjectionOnto
  (P (chartPartial b (linkChartVector x c) p.val)).val

/-- The spherical second fundamental form evaluated on the projections of
ambient coordinate vectors `a` and `b` to the link tangent fiber. -/
def linkSecondFormFrame (A : LinkAtlas l Γ) (i : Fin A.count)
    (p : (A.param i).source) (a b : Fin d) : Vec d :=
  let x : Vec l → Γ := A.param i
  ∑ h : Fin l, ∑ j : Fin l,
    (projectedChartCoeff x p.val h a * projectedChartCoeff x p.val j b) •
      linkSecondFormCoord A i p h j

/-- The chart value of `𝒥Γ u`: the normal connection Laplacian plus
the second fundamental form potential `∑ a b, ⟪Aab, u⟫ • Aab`. -/
def linkJacobiAt (A : LinkAtlas l Γ) (u : SmoothNormalSection A)
    (i : Fin A.count) (p : (A.param i).source) : Vec d :=
  let v := (u.val ((A.param i) p.val)).val
  linkNormalLaplacianAt A u i p +
    ∑ a : Fin d, ∑ b : Fin d,
      let B := linkSecondFormFrame A i p a b
      ⟪B, v⟫_ℝ • B

/-- The equation `-𝒥Γ u = μ u` on the whole link, expressed on every
chart source. This predicate includes the zero section; it specifies the
equation defining the eigenspace, not membership in an eigenbasis. -/
def satisfies_link_eigen_equation (A : LinkAtlas l Γ) (μ : ℝ)
    (u : SmoothNormalSection A) : Prop :=
  ∀ (i : Fin A.count) (p : (A.param i).source),
    -(linkJacobiAt A u i p) = μ • (u.val ((A.param i) p.val)).val

end

end Schauder
