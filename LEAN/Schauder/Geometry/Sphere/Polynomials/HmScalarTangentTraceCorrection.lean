import Schauder.Geometry.Sphere.Jacobi.HmTangentTraceSplit

namespace Schauder

open scoped BigOperators InnerProductSpace

theorem hm_sum_scalar_tangent_hessian_eq (θ : hmSphere)
    (D : Vec 3 →L[ℝ] ℝ) (B : Vec 3 →L[ℝ] Vec 3 →L[ℝ] ℝ) :
    let e : Fin 3 → Vec 3 := fun a => EuclideanSpace.single a 1
    (∑ a : Fin 3,
      (B (hmTangentProjection θ (e a)) (hmTangentProjection θ (e a)) -
        ‖hmTangentProjection θ (e a)‖ ^ 2 * D θ.val)) =
      (∑ a : Fin 3, B (e a) (e a)) - B θ.val θ.val - 2 * D θ.val := by
  classical
  let e : Fin 3 → Vec 3 := fun a => EuclideanSpace.single a 1
  change
    (∑ a : Fin 3,
      (B (hmTangentProjection θ (e a)) (hmTangentProjection θ (e a)) -
        ‖hmTangentProjection θ (e a)‖ ^ 2 * D θ.val)) =
      (∑ a : Fin 3, B (e a) (e a)) - B θ.val θ.val - 2 * D θ.val
  let Bₗ : Vec 3 →ₗ[ℝ] Vec 3 →ₗ[ℝ] ℝ :=
    { toFun := fun u => (B u).toLinearMap
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro w
        exact congrArg (fun f : Vec 3 →L[ℝ] ℝ => f w) (B.map_add u v)
      map_smul' := by
        intro c u
        apply LinearMap.ext
        intro w
        exact congrArg (fun f : Vec 3 →L[ℝ] ℝ => f w) (B.map_smul c u) }
  have hB :
      (∑ a : Fin 3, B (hmTangentProjection θ (e a)) (hmTangentProjection θ (e a))) +
        B θ.val θ.val = ∑ a : Fin 3, B (e a) (e a) :=
    hm_sum_bilinear_tangentProjection_add_radial θ Bₗ
  let I : Vec 3 →ₗ[ℝ] Vec 3 →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => ⟪u, v⟫_ℝ
          map_add' := fun v w => inner_add_right u v w
          map_smul' := fun c v => real_inner_smul_right u v c }
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro w
        exact inner_add_left u v w
      map_smul' := by
        intro c u
        apply LinearMap.ext
        intro w
        exact real_inner_smul_left u w c }
  have hθ : ‖θ.val‖ = 1 := by
    have hmem : θ.val ∈ Metric.sphere (0 : Vec 3) 1 := θ.property
    simpa only [dist_zero_right] using Metric.mem_sphere.mp hmem
  have he (a : Fin 3) : ‖e a‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp [e, EuclideanSpace.inner_single_left]
  have hAmbient : (∑ a : Fin 3, ‖e a‖ ^ 2) = 3 := by
    simp only [he, Fin.sum_univ_three]
    norm_num
  have hTrace :
      (∑ a : Fin 3, ⟪hmTangentProjection θ (e a), hmTangentProjection θ (e a)⟫_ℝ) +
        ⟪θ.val, θ.val⟫_ℝ = ∑ a : Fin 3, ⟪e a, e a⟫_ℝ :=
    hm_sum_bilinear_tangentProjection_add_radial θ I
  have hProjected : (∑ a : Fin 3, ‖hmTangentProjection θ (e a)‖ ^ 2) = 2 := by
    simp only [real_inner_self_eq_norm_sq, hθ, one_pow, hAmbient] at hTrace
    linarith only [hTrace]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hProjected, eq_sub_of_add_eq hB]

end Schauder
