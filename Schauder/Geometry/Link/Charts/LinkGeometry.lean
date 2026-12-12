import Schauder.Basic

/-!
# Spherical normal fibers and differentiation along link curves

Represent the image of a link in the unit sphere by a subset `Γ` of the
ambient Euclidean space. At a point `θ` of a smooth embedded link, velocities
of differentiable curves in `Γ` give its tangent directions. The spherical
normal fiber is perpendicular both to those directions and to `θ` itself.

Along a differentiable curve in the link, the induced normal connection
projects the ambient derivative of a normal section back to the normal fiber.
The induced Levi-Civita connection similarly projects the derivative of a
tangent field to the tangent fiber. Both connections enter the derivative
of a normal-valued covariant tensor.

For pointwise tensor norms we contract in each tangent slot using the
orthogonal projections of the ambient Euclidean coordinate vectors.
-/

namespace Schauder

open scoped InnerProductSpace BigOperators

/-- Ambient velocities at time zero of differentiable curves through `θ`
that take their values in `Γ`. -/
def linkVelocities {d : ℕ} (Γ : Set (Vec d)) (θ : Γ) : Set (Vec d) :=
  {v | ∃ c : ℝ → Vec d, c 0 = θ.val ∧ (∀ t, c t ∈ Γ) ∧
    HasDerivAt c v 0}

/-- The spherical normal fiber at `θ`. For a smooth link in the unit
sphere, adjoining the radial vector to the link velocities before taking
the orthogonal complement removes the radial normal of the sphere. -/
noncomputable def sphericalNormalFiber {d : ℕ} (Γ : Set (Vec d)) (θ : Γ) :
    Submodule ℝ (Vec d) :=
  (Submodule.span ℝ (insert θ.val (linkVelocities Γ θ)))ᗮ

/-- A section of the spherical normal fibers, without a regularity assumption. -/
abbrev NormalSection {d : ℕ} (Γ : Set (Vec d)) :=
  (θ : Γ) → sphericalNormalFiber Γ θ

/-- Normal covariant derivative of `u` along `c` at time `t`, obtained by
orthogonally projecting the ambient derivative of `u ∘ c`. -/
noncomputable def normalDerivAlong {d : ℕ} {Γ : Set (Vec d)}
    (u : NormalSection Γ) (c : ℝ → Γ) (t : ℝ)
    (_hc : DifferentiableAt ℝ (fun s => (c s).val) t)
    (_hu : DifferentiableAt ℝ (fun s => (u (c s)).val) t) :
    sphericalNormalFiber Γ (c t) :=
  (sphericalNormalFiber Γ (c t)).orthogonalProjectionOnto
    (deriv (fun s => (u (c s)).val) t)

/-- The embedded tangent fiber of a smooth link, spanned by its curve velocities.
Unlike the orthogonal complement of the spherical normal fiber, this does not
include the radial direction. -/
noncomputable def linkTangentFiber {d : ℕ} (Γ : Set (Vec d)) (θ : Γ) :
    Submodule ℝ (Vec d) :=
  Submodule.span ℝ (linkVelocities Γ θ)

/-- Levi-Civita derivative along a link curve for the induced metric:
project the ambient derivative of the tangent field to the tangent fiber. -/
noncomputable def tangentDerivAlong {d : ℕ} {Γ : Set (Vec d)}
    (c : ℝ → Γ) (t : ℝ) (X : (s : ℝ) → linkTangentFiber Γ (c s))
    (_hc : DifferentiableAt ℝ (fun s => (c s).val) t)
    (_hX : DifferentiableAt ℝ (fun s => (X s).val) t) :
    linkTangentFiber Γ (c t) :=
  (linkTangentFiber Γ (c t)).orthogonalProjectionOnto
    (deriv (fun s => (X s).val) t)

/-- A normal-valued covariant `j`-tensor field on the link, without a
regularity assumption. Its arguments are tangent vectors at the same point. -/
abbrev NormalTensorSection {d : ℕ} (Γ : Set (Vec d)) (j : ℕ) :=
  (θ : Γ) → ContinuousMultilinearMap ℝ
    (fun _ : Fin j => linkTangentFiber Γ θ) (sphericalNormalFiber Γ θ)

/-- Evaluation of the covariant derivative of `T` along `c` on tangent
fields `X`. Subtracting the Levi-Civita derivative in each argument removes
the change due to motion of that argument. -/
noncomputable def normalTensorDerivAlong {d j : ℕ} {Γ : Set (Vec d)}
    (T : NormalTensorSection Γ j) (c : ℝ → Γ) (t : ℝ)
    (X : (s : ℝ) → Fin j → linkTangentFiber Γ (c s))
    (hc : DifferentiableAt ℝ (fun s => (c s).val) t)
    (hX : ∀ i, DifferentiableAt ℝ (fun s => (X s i).val) t)
    (_hTX : DifferentiableAt ℝ (fun s => (T (c s) (X s)).val) t) :
    sphericalNormalFiber Γ (c t) :=
  (sphericalNormalFiber Γ (c t)).orthogonalProjectionOnto
      (deriv (fun s => (T (c s) (X s)).val) t) -
    ∑ i : Fin j, T (c t) (Function.update (X t) i
      (tangentDerivAlong c t (fun s => X s i) hc (hX i)))

/-- Tangent projection of the `a`-th ambient Euclidean coordinate vector. -/
noncomputable def projectedTangentCoord {d : ℕ} {Γ : Set (Vec d)}
    (θ : Γ) (a : Fin d) : linkTangentFiber Γ θ :=
  (linkTangentFiber Γ θ).orthogonalProjectionOnto (EuclideanSpace.single a 1)

/-- Squared pointwise tensor norm induced by the tangent and normal metrics.
The projected ambient coordinate vectors give a Parseval frame in each input
slot. At order zero the sum has just the empty tuple of inputs. -/
noncomputable def normalTensorNormSq {d j : ℕ} {Γ : Set (Vec d)}
    (T : NormalTensorSection Γ j) (θ : Γ) : ℝ :=
  ∑ a : Fin j → Fin d, ‖T θ (fun i => projectedTangentCoord θ (a i))‖ ^ 2

end Schauder
