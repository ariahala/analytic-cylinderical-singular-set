import Schauder.Geometry.Sphere.Polynomials.HmScalarAmbientRadial

namespace Schauder

local notation "Vec" => (fun n : ℕ => EuclideanSpace ℝ (Fin n))

/-- The mixed ambient Hessian of a homogeneous scalar function, with its final slot radial. -/
theorem hmScalar_mixed_radial_fderiv_of_homogeneous (m : ℕ)
    {F : Vec 3 → ℝ} (hF : ContDiff ℝ 2 F)
    (hhom : ∀ (t : ℝ) (y : Vec 3), F (t • y) = t ^ m * F y)
    (x v : Vec 3) :
    fderiv ℝ (fderiv ℝ F) x v x = ((m : ℝ) - 1) * fderiv ℝ F x v := by
  have hdiff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hEuler : (fun y : Vec 3 => fderiv ℝ F y y) =
      (fun y : Vec 3 => (m : ℝ) • F y) := by
    funext y
    have hline' : HasDerivAt (fun t : ℝ => t • y) y 1 := by
      simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const y
    have hline : F ∘ (fun t : ℝ => t • y) =
        (fun t : ℝ => t ^ m * F y) :=
      funext fun t => hhom t y
    have hleft :=
      (hdiff ((1 : ℝ) • y)).hasFDerivAt.comp_hasDerivAt (1 : ℝ) hline'
    rw [hline] at hleft
    have hright := (((hasDerivAt_id' (1 : ℝ)).pow m).mul_const (F y)).deriv
    simpa only [one_smul, id_eq, one_pow, one_mul, mul_one, smul_eq_mul] using
      hleft.deriv.symm.trans hright
  have hgrad : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hgrad' : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x :=
    (hgrad.differentiable (by norm_num) x).hasFDerivAt
  have hid : HasFDerivAt (id : Vec 3 → Vec 3) (ContinuousLinearMap.id ℝ (Vec 3)) x :=
    hasFDerivAt_id x
  have heval := hgrad'.clm_apply hid
  change HasFDerivAt (fun y : Vec 3 => fderiv ℝ F y y) _ x at heval
  have hscaled := (hdiff x).hasFDerivAt.const_smul (m : ℝ)
  change HasFDerivAt (fun y : Vec 3 => (m : ℝ) • F y) _ x at hscaled
  rw [← hEuler] at hscaled
  have hsum := congrArg (fun L : Vec 3 →L[ℝ] ℝ => L v)
    (heval.fderiv.symm.trans hscaled.fderiv)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply, id_eq, smul_eq_mul] at hsum
  rw [sub_mul, one_mul]
  exact eq_sub_of_add_eq ((add_comm _ _).trans hsum)

end Schauder
