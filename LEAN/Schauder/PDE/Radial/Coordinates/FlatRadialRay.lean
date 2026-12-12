import Schauder.PDE.Radial.Coordinates.FlatCartesianChart

namespace Schauder

noncomputable section

/-- The linear embedding of the radial and tangential variables along a
radial coordinate ray in flat Cartesian space. -/
def flatRadialRay {k n : ℕ} (i : Fin k) : Point n →L[ℝ] Vec (k + n) :=
  let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
  let e := EuclideanSpace.basisFun (Fin k) ℝ i
  let A := (LinearIsometry.toSpanSingleton ℝ (Vec k)
    (v := e) ((EuclideanSpace.basisFun (Fin k) ℝ).norm_eq_one i)).toContinuousLinearMap
  L.symm.toContinuousLinearMap.comp
    ((A.comp (ContinuousLinearMap.fst ℝ ℝ (Vec n))).prod
      (ContinuousLinearMap.snd ℝ ℝ (Vec n)))

theorem finAddEquivProd_flatRadialRay {k n : ℕ} (i : Fin k) (p : Point n) :
    (EuclideanSpace.finAddEquivProd : Vec (k + n) ≃L[ℝ] Vec k × Vec n)
      (flatRadialRay i p) = (p.1 • EuclideanSpace.basisFun (Fin k) ℝ i, p.2) := by
  change (EuclideanSpace.finAddEquivProd : Vec (k + n) ≃L[ℝ] Vec k × Vec n)
    ((EuclideanSpace.finAddEquivProd : Vec (k + n) ≃L[ℝ] Vec k × Vec n).symm
      (p.1 • EuclideanSpace.basisFun (Fin k) ℝ i, p.2)) = _
  exact ContinuousLinearEquiv.apply_symm_apply _ _

theorem norm_sq_flatRadialRay {k n : ℕ} (i : Fin k) (p : Point n) :
    ‖flatRadialRay i p‖ ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 := by
  rw [(finAddEquivProd_volume_and_norm k n).2, finAddEquivProd_flatRadialRay]
  simp only [norm_smul, OrthonormalBasis.norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs]

/-- The Euclidean distance along the ray is bounded by the joint distance. -/
theorem dist_flatRadialRay_le_jointDist {k n : ℕ} (i : Fin k) (p q : Point n) :
    dist (flatRadialRay i p) (flatRadialRay i q) ≤ jointDist p q := by
  rw [dist_eq_norm, ← map_sub, ← Real.sqrt_sq (norm_nonneg (flatRadialRay i (p - q))),
    norm_sq_flatRadialRay, Real.sqrt_le_iff]
  change 0 ≤ |p.1 - q.1| + ‖p.2 - q.2‖ ∧
    (p.1 - q.1) ^ 2 + ‖p.2 - q.2‖ ^ 2 ≤ (|p.1 - q.1| + ‖p.2 - q.2‖) ^ 2
  refine ⟨add_nonneg (abs_nonneg _) (norm_nonneg _), ?_⟩
  nlinarith only [sq_abs (p.1 - q.1), mul_nonneg
    (abs_nonneg (p.1 - q.1)) (norm_nonneg (p.2 - q.2))]

/-- Unit coordinate directions restrict to unit vectors along the ray. -/
theorem norm_flatRadialRay_coordDir {k n : ℕ} (i : Fin k) (j : Fin (n + 1)) :
    ‖flatRadialRay i (coordDir n j)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_flatRadialRay]
  refine Fin.cases ?_ (fun a => ?_) j
  · simp [coordDir, radialDir]
  · simp [coordDir, tangentDir, ← EuclideanSpace.basisFun_apply,
      OrthonormalBasis.norm_eq_one]

/-- A fixed radius leaves room for an interior Poisson ball around every point
of the radial ray over the half-cylinder. -/
theorem flatRadialRay_halfCylinder_ball_subset {k n : ℕ} (i : Fin k)
    {p : Point n} (hp : p ∈ cylinder n (1 / 2)) :
    Metric.ball (flatRadialRay i p) (1 / 64) ⊆ Metric.ball 0 (3 / 4) := by
  have hr : 0 < p.1 ∧ p.1 < (1 / 2 : ℝ) := hp.1
  have hy : ‖p.2‖ < (1 / 2 : ℝ) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hp.2
  have H : ‖flatRadialRay i p‖ < (23 / 32 : ℝ) := by
    by_contra! h
    have hsq := norm_sq_flatRadialRay i p
    nlinarith only [hsq,
      mul_nonneg (sub_nonneg.mpr hr.2.le) (add_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hr.1.le),
      mul_nonneg (sub_nonneg.mpr hy.le) (show 0 ≤ (1 / 2 : ℝ) + ‖p.2‖ by positivity),
      mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ ‖flatRadialRay i p‖ + (23 / 32 : ℝ) by positivity)]
  intro x hx
  apply Metric.mem_ball.mpr
  calc
    dist x 0 ≤ dist x (flatRadialRay i p) + dist (flatRadialRay i p) 0 :=
      dist_triangle _ _ _
    _ < 3 / 4 := by
      rw [dist_zero_right]
      linarith only [Metric.mem_ball.mp hx, H]

end

end Schauder
