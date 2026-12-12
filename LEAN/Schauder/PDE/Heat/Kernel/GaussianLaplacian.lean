import Schauder.PDE.Heat.Kernel.GaussianDerivatives

/-!
# Spatial trace of the base heat Gaussian
-/

namespace Schauder

open scoped BigOperators RealInnerProductSpace

/-- The trace of the spatial Hessian of the base heat Gaussian in an orthonormal basis. -/
theorem sum_heatGaussian_second_derivatives {N : ℕ}
    (e : OrthonormalBasis (Fin N) ℝ (Vec N)) (x : Vec N) :
    (∑ i, fderiv ℝ (fun y : Vec N => fderiv ℝ heatGaussian y (e i)) x (e i)) =
      (‖x‖ ^ 2 / 4 - (N : ℝ) / 2) * heatGaussian x := by
  have hParseval : (∑ i, ⟪x, e i⟫ ^ 2) = ‖x‖ ^ 2 := by
    simpa only [real_inner_comm x] using e.sum_sq_inner_right x
  have hUnit (i : Fin N) : ⟪e i, e i⟫ = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, e.orthonormal.norm_eq_one i, one_pow]
  calc
    (∑ i, fderiv ℝ (fun y : Vec N => fderiv ℝ heatGaussian y (e i)) x (e i)) =
        ∑ i, (⟪x, e i⟫ ^ 2 * (1 / 4) - 1 / 2) * heatGaussian x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [fderiv_fderiv_heatGaussian_apply, hUnit i]
      ring
    _ = ((∑ i, ⟪x, e i⟫ ^ 2) * (1 / 4) - (∑ _i : Fin N, (1 / 2 : ℝ))) *
        heatGaussian x := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
    _ = (‖x‖ ^ 2 / 4 - (N : ℝ) / 2) * heatGaussian x := by
      rw [hParseval]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end Schauder
