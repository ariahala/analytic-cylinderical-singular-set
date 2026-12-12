import Schauder.Geometry.Sphere.Polynomials.HmScalarAmbientRadial
import Schauder.Geometry.Sphere.Jacobi.HmTangentTraceSplit

namespace Schauder

open scoped BigOperators

/-- For a homogeneous polynomial with vanishing ambient Hessian trace at a unit point, the mean-curvature-corrected tangent trace has the scalar spherical eigenvalue. -/
theorem hm_corrected_tangent_trace_homogeneous_polynomial
    (P : MvPolynomial (Fin 3) ℝ) (m : ℕ) (hP : P.IsHomogeneous m) (θ : hmSphere) :
    let F : Vec 3 → ℝ := fun x => MvPolynomial.eval (fun a => x a) P
    (∑ a : Fin 3,
      let e : Vec 3 := EuclideanSpace.single a 1
      fderiv ℝ (fderiv ℝ F) θ.val e e) = 0 →
    (∑ a : Fin 3,
      let v := hmTangentProjection θ (EuclideanSpace.single a 1)
      fderiv ℝ (fderiv ℝ F) θ.val v v) - 2 * fderiv ℝ F θ.val θ.val =
      -((m : ℝ) * ((m : ℝ) + 1)) * F θ.val := by
  intro F htrace
  let H := fderiv ℝ (fderiv ℝ F) θ.val
  let B : Vec 3 →ₗ[ℝ] Vec 3 →ₗ[ℝ] ℝ :=
    { toFun := fun u => (H u).toLinearMap
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro w
        exact congrArg (fun L : Vec 3 →L[ℝ] ℝ => L w) (map_add H u v)
      map_smul' := by
        intro c u
        apply LinearMap.ext
        intro w
        exact congrArg (fun L : Vec 3 →L[ℝ] ℝ => L w) (map_smul H c u) }
  let T : ℝ := ∑ a : Fin 3,
    let v := hmTangentProjection θ (EuclideanSpace.single a 1)
    H v v
  have hsplit : T + H θ.val θ.val = 0 := calc
    _ = ∑ a : Fin 3, H (EuclideanSpace.single a 1) (EuclideanSpace.single a 1) :=
      hm_sum_bilinear_tangentProjection_add_radial θ B
    _ = 0 := htrace
  have htangent : T = -(H θ.val θ.val) := by
    linarith only [hsplit]
  have hradial :
      fderiv ℝ F θ.val θ.val = (m : ℝ) * F θ.val ∧
        H θ.val θ.val = (m : ℝ) * ((m : ℝ) - 1) * F θ.val :=
    homogeneous_polynomial_ambient_radial hP θ.val
  change T - 2 * fderiv ℝ F θ.val θ.val = _
  rw [htangent, hradial.1, hradial.2]
  ring

end Schauder
