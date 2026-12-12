import Schauder.PDE.Radial.Coordinates.FlatRadialRay

namespace Schauder

/-- On a positive ray the radial lift map recovers the cylinder point. -/
theorem flatRadialRay_to_cylinder {k n : ℕ} (i : Fin k) (p : Point n) (h : 0 ≤ p.1) :
    let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    (‖(L (flatRadialRay i p)).1‖, (L (flatRadialRay i p)).2) = p := by
  intro L
  rw [finAddEquivProd_flatRadialRay]
  apply Prod.ext
  · simp only [norm_smul, OrthonormalBasis.norm_eq_one, mul_one, Real.norm_of_nonneg h]
  · rfl

/-- The selected flat coordinate is exactly the ray's radial parameter. -/
theorem flatRadialRay_coordinate {k n : ℕ} (i : Fin k) (p : Point n) :
    flatRadialRay i p (Fin.castAdd n i) = p.1 := by
  have h := congrArg (fun q : Vec k × Vec n => q.1 i) (finAddEquivProd_flatRadialRay i p)
  change flatRadialRay i p (Fin.castAdd n i) =
    (p.1 • EuclideanSpace.basisFun (Fin k) ℝ i) i at h
  simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply] using h

/-- The entire half-cylinder lies in the region covered by the localized
second interior estimate. -/
theorem flatRadialRay_halfCylinder_mem_ball {k n : ℕ} (i : Fin k)
    {p : Point n} (hp : p ∈ cylinder n (1 / 2)) :
    flatRadialRay i p ∈ Metric.ball 0 (23 / 32) := by
  have hr : 0 < p.1 ∧ p.1 < (1 / 2 : ℝ) := hp.1
  have hy : ‖p.2‖ < (1 / 2 : ℝ) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hp.2
  rw [Metric.mem_ball, dist_zero_right]
  by_contra! h
  nlinarith only [norm_sq_flatRadialRay i p,
    mul_nonneg (sub_nonneg.mpr hr.2.le)
      (add_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hr.1.le),
    mul_nonneg (sub_nonneg.mpr hy.le) (show 0 ≤ (1 / 2 : ℝ) + ‖p.2‖ by positivity),
    mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ ‖flatRadialRay i p‖ + (23 / 32 : ℝ) by positivity)]

end Schauder
