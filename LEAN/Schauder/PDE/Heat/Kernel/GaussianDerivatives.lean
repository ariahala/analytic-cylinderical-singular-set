import Schauder.Basic

/-!
# Spatial derivatives of the base heat Gaussian
-/

namespace Schauder

open scoped RealInnerProductSpace

noncomputable section

variable {N : ℕ}

/-- The unnormalized heat Gaussian at unit time. -/
def heatGaussian (x : Vec N) : ℝ :=
  Real.exp (-(‖x‖ ^ 2) / 4)

private theorem gaussian_innerSL_apply (x a : Vec N) :
    innerSL ℝ x a = ⟪x, a⟫ := rfl

private theorem hasFDerivAt_heatGaussian (x : Vec N) :
    HasFDerivAt heatGaussian
      ((heatGaussian x * (-(1 : ℝ) / 2)) • innerSL ℝ x) x := by
  have hArg : HasFDerivAt (fun y : Vec N => -(‖y‖ ^ 2) / 4)
      ((-(1 : ℝ) / 2) • innerSL ℝ x) x := by
    have hFun : (fun y : Vec N => (-(1 : ℝ) / 4) * ‖y‖ ^ 2) =
        (fun y : Vec N => -(‖y‖ ^ 2) / 4) := by
      funext y
      ring
    rw [← hFun]
    convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(1 : ℝ) / 4) using 1
    ext a
    simp [two_smul, two_nsmul, gaussian_innerSL_apply] <;> ring
  change HasFDerivAt (fun y : Vec N => Real.exp (-(‖y‖ ^ 2) / 4)) _ x
  simpa only [heatGaussian, smul_smul] using hArg.exp

/-- The first spatial derivative of the base Gaussian in direction `a`. -/
theorem fderiv_heatGaussian_apply (x a : Vec N) :
    fderiv ℝ heatGaussian x a = -⟪x, a⟫ / 2 * heatGaussian x := by
  rw [(hasFDerivAt_heatGaussian x).fderiv]
  simp only [smul_apply, smul_eq_mul, gaussian_innerSL_apply]
  ring

private theorem hasFDerivAt_gaussian_inner (x a : Vec N) :
    HasFDerivAt (fun y : Vec N => ⟪y, a⟫) (innerSL ℝ a) x := by
  have hFun : (fun y : Vec N => ⟪y, a⟫) = (innerSL ℝ a : Vec N → ℝ) := by
    funext y
    rw [gaussian_innerSL_apply, real_inner_comm y a]
  rw [hFun]
  exact (innerSL ℝ a).hasFDerivAt

/-- The spatial derivative in direction `b` of the first derivative in direction `a`. -/
theorem fderiv_fderiv_heatGaussian_apply (x a b : Vec N) :
    fderiv ℝ (fun y : Vec N => fderiv ℝ heatGaussian y a) x b =
      (⟪x, a⟫ * ⟪x, b⟫ / 4 - ⟪a, b⟫ / 2) * heatGaussian x := by
  have hLinear := (hasFDerivAt_gaussian_inner x a).const_mul (-(1 : ℝ) / 2)
  have hProduct := hLinear.mul (hasFDerivAt_heatGaussian x)
  change HasFDerivAt (fun y : Vec N => ((-(1 : ℝ) / 2) * ⟪y, a⟫) * heatGaussian y)
    _ x at hProduct
  have hProfile : (fun y : Vec N => fderiv ℝ heatGaussian y a) =
      (fun y : Vec N => ((-(1 : ℝ) / 2) * ⟪y, a⟫) * heatGaussian y) := by
    funext y
    rw [fderiv_heatGaussian_apply]
    ring
  rw [hProfile, hProduct.fderiv]
  simp only [ContinuousLinearMap.add_apply, smul_apply, smul_eq_mul, gaussian_innerSL_apply]
  ring

/-- The spatial derivative in direction `c` of the second derivative in directions `a` and `b`. -/
theorem fderiv_fderiv_fderiv_heatGaussian_apply (x a b c : Vec N) :
    fderiv ℝ
      (fun y : Vec N => fderiv ℝ (fun z : Vec N => fderiv ℝ heatGaussian z a) y b) x c =
      (-(⟪x, a⟫ * ⟪x, b⟫ * ⟪x, c⟫) / 8 +
        (⟪a, b⟫ * ⟪x, c⟫ + ⟪a, c⟫ * ⟪x, b⟫ + ⟪b, c⟫ * ⟪x, a⟫) / 4) *
        heatGaussian x := by
  have hPair := (hasFDerivAt_gaussian_inner x a).mul (hasFDerivAt_gaussian_inner x b)
  change HasFDerivAt (fun y : Vec N => ⟪y, a⟫ * ⟪y, b⟫) _ x at hPair
  have hQuadratic := (hPair.const_mul (1 / 4 : ℝ)).sub_const (⟪a, b⟫ / 2)
  have hProduct := hQuadratic.mul (hasFDerivAt_heatGaussian x)
  change HasFDerivAt
    (fun y : Vec N => ((1 / 4 : ℝ) * (⟪y, a⟫ * ⟪y, b⟫) - ⟪a, b⟫ / 2) * heatGaussian y)
    _ x at hProduct
  have hProfile :
      (fun y : Vec N => fderiv ℝ (fun z : Vec N => fderiv ℝ heatGaussian z a) y b) =
        (fun y : Vec N => ((1 / 4 : ℝ) * (⟪y, a⟫ * ⟪y, b⟫) - ⟪a, b⟫ / 2) *
          heatGaussian y) := by
    funext y
    rw [fderiv_fderiv_heatGaussian_apply]
    ring
  rw [hProfile, hProduct.fderiv]
  simp only [ContinuousLinearMap.add_apply, smul_apply, smul_eq_mul, gaussian_innerSL_apply]
  ring

end

end Schauder
