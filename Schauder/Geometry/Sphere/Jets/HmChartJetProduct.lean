import Schauder.Geometry.Sphere.LowModes.HmRotationChartJet

namespace Schauder

/-- The first spherical covariant chart jet obeys the scalar product rule. -/
theorem hmChartJet_one_smul_field (x : Vec 2 → hmSphere)
    (a : hmSphere → ℝ) (u : hmSphere → Vec 3) (p : Vec 2) (I : Fin 1 → Fin 2)
    (ha : DifferentiableAt ℝ (fun q => a (x q)) p)
    (hu : DifferentiableAt ℝ (fun q => u (x q)) p)
    (htan : hmTangentProjection (x p) (u (x p)) = u (x p)) :
    hmChartJet x (fun θ => a θ • u θ) 1 p I =
      a (x p) • hmChartJet x u 1 p I +
        chartPartial (I 0) (fun q => a (x q)) p • u (x p) := by
  have hpartial :
      chartPartial (I 0) (fun q => a (x q) • u (x q)) p =
        a (x p) • chartPartial (I 0) (fun q => u (x q)) p +
          chartPartial (I 0) (fun q => a (x q)) p • u (x p) := by
    have h := congrArg
      (fun L : Vec 2 →L[ℝ] Vec 3 => L (EuclideanSpace.single (I 0) 1))
      (ha.hasFDerivAt.smul hu.hasFDerivAt).fderiv
    have hsmul :
        ((fun q : Vec 2 => a (x q)) • (fun q : Vec 2 => u (x q))) =
          (fun q : Vec 2 => a (x q) • u (x q)) := by
      funext q
      rfl
    rw [hsmul] at h
    simpa only [chartPartial, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, add_comm] using h
  have hproj_add (v w : Vec 3) :
      hmTangentProjection (x p) (v + w) =
        hmTangentProjection (x p) v + hmTangentProjection (x p) w := by
    simp only [hmTangentProjection, inner_add_left, add_smul]
    abel
  have hproj_smul (c : ℝ) (v : Vec 3) :
      hmTangentProjection (x p) (c • v) = c • hmTangentProjection (x p) v := by
    simp only [hmTangentProjection, real_inner_smul_left, smul_sub, smul_smul]
  simp only [hmChartJet, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  rw [hpartial, hproj_add, hproj_smul, hproj_smul, htan]

end Schauder
