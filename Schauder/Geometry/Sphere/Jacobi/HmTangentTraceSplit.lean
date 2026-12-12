import Schauder.HarmonicMapFixedEstimate

namespace Schauder

open scoped BigOperators InnerProductSpace

theorem hm_sum_bilinear_tangentProjection_add_radial (θ : hmSphere)
    (B : Vec 3 →ₗ[ℝ] Vec 3 →ₗ[ℝ] ℝ) :
    let e : Fin 3 → Vec 3 := fun a => EuclideanSpace.single a 1
    (∑ a : Fin 3, B (hmTangentProjection θ (e a)) (hmTangentProjection θ (e a))) +
        B θ.val θ.val = ∑ a : Fin 3, B (e a) (e a) := by
  classical
  let e : Fin 3 → Vec 3 := fun a => EuclideanSpace.single a 1
  let x : Vec 3 := θ.val
  let c : Fin 3 → ℝ := fun a => x a
  have he (a : Fin 3) : ⟪e a, x⟫_ℝ = c a := by
    simp [e, c, EuclideanSpace.inner_single_left]
  have hx : (∑ a : Fin 3, c a • e a) = x := by
    ext i
    change (∑ a : Fin 3, c a • e a) i = x i
    fin_cases i <;>
      simp (disch := decide) [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, e, c]
  have hnorm : ‖x‖ = 1 := by
    have hθ : θ.val ∈ Metric.sphere (0 : Vec 3) 1 := θ.property
    simpa only [dist_zero_right] using Metric.mem_sphere.mp hθ
  have hsq : (∑ a : Fin 3, c a * c a) = 1 := calc
    (∑ a : Fin 3, c a * c a) = ⟪∑ a : Fin 3, c a • e a, x⟫_ℝ := by
      simp only [sum_inner, real_inner_smul_left, he]
    _ = 1 := by
      simp only [hx, real_inner_self_eq_norm_sq, hnorm, one_pow]
  have hleft : (∑ a : Fin 3, c a * B (e a) x) = B x x := calc
    _ = B (∑ a : Fin 3, c a • e a) x := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    _ = _ := by rw [hx]
  have hright : (∑ a : Fin 3, c a * B x (e a)) = B x x := calc
    _ = B x (∑ a : Fin 3, c a • e a) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := by rw [hx]
  have hradial : (∑ a : Fin 3, (c a * c a) * B x x) = B x x := by
    rw [← Finset.sum_mul, hsq, one_mul]
  have hexpand (a : Fin 3) :
      B (e a - c a • x) (e a - c a • x) =
        B (e a) (e a) - c a * B (e a) x - c a * B x (e a) +
          (c a * c a) * B x x := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  change (∑ a : Fin 3, B (e a - ⟪e a, x⟫_ℝ • x) (e a - ⟪e a, x⟫_ℝ • x)) +
    B x x = ∑ a : Fin 3, B (e a) (e a)
  simp only [he, hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, hleft, hright,
    hradial]
  ring

end Schauder
