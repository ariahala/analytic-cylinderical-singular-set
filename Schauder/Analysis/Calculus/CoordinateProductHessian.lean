import Schauder.Basic

namespace Schauder

/-- Recover the coordinate-weighted second derivative from the second derivative
of the coordinate product and its two first-order terms. -/
theorem coordinateProduct_weighted_hessian
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ℓ : E →L[ℝ] ℝ) (v : E → F) (p a b : E)
    (hv : ContDiffAt ℝ 2 v p) :
    let W : E → F := fun q => ℓ q • v q
    ℓ p • ((fderiv ℝ (fderiv ℝ v) p a) b) =
      (fderiv ℝ (fderiv ℝ W) p a) b -
        ℓ a • (fderiv ℝ v p b) - ℓ b • (fderiv ℝ v p a) := by
  intro W
  have hW : ContDiffAt ℝ 2 W p := ℓ.contDiff.contDiffAt.smul hv
  have hvNear : ∀ᶠ q in nhds p, DifferentiableAt ℝ v q := by
    first
    | exact hv.eventually_differentiableAt (by decide)
    | filter_upwards [hv.eventually (by decide)] with q hq
      exact hq.differentiableAt (by decide)
  have hfirst :
      (fun q => fderiv ℝ W q b) =ᶠ[nhds p]
        (fun q => ℓ q • fderiv ℝ v q b + ℓ b • v q) := by
    filter_upwards [hvNear] with q hq
    have hqW : HasFDerivAt W _ q := ℓ.hasFDerivAt.smul hq.hasFDerivAt
    simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, add_comm] using
      congrArg (fun D : E →L[ℝ] F => D b) hqW.fderiv
  have fderiv_regular {u : E → F} (hu : ContDiffAt ℝ 2 u p) :
      ContDiffAt ℝ 1 (fderiv ℝ u) p := by
    first
    | exact hu.fderiv_right (by decide)
    | exact hu.fderiv_right (by norm_num)
    | exact hu.fderiv_right
  have hv' := ((fderiv_regular hv).differentiableAt (by decide)).hasFDerivAt
  have hW' := ((fderiv_regular hW).differentiableAt (by decide)).hasFDerivAt
  let ev : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F b
  have hev (D : E →L[ℝ] F) : ev D = D b := rfl
  have hvEval := ev.hasFDerivAt.comp p hv'
  have hWEval := ev.hasFDerivAt.comp p hW'
  have hvAt := (hv.differentiableAt (by decide)).hasFDerivAt
  have hproduct := (ℓ.hasFDerivAt.smul hvEval).add (hvAt.const_smul (ℓ b))
  first
  | have hproductW := hproduct.congr_of_eventuallyEq hfirst
  | have hproductW := hproduct.congr_of_eventuallyEq hfirst.symm
  have ha := congrArg (fun D : E →L[ℝ] F => D a) (hWEval.unique hproductW)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    Function.comp_apply, hev] at ha
  rw [ha]
  abel

/-- On the ball of radius `3/4`, multiplying by a Cartesian coordinate
bounds the derivative by the sum of the original value and derivative bounds. -/
theorem norm_fderiv_coordinate_smul_le_of_mem_ball_three_quarters
    {d m : ℕ} (i : Fin d) {v : Vec d → Vec m} {p : Vec d}
    (hp : p ∈ Metric.ball (0 : Vec d) (3 / 4))
    (hv : DifferentiableAt ℝ v p) {M A : ℝ}
    (hM : ‖v p‖ ≤ M) (hA : ‖fderiv ℝ v p‖ ≤ A) :
    ‖fderiv ℝ (fun x => x i • v x) p‖ ≤ M + A := by
  let ℓ : Vec d →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcoordinate (q : Vec d) : ‖ℓ q‖ ≤ ‖q‖ := PiLp.norm_apply_le q i
  have hp₁ : ‖ℓ p‖ ≤ 1 := by
    refine (hcoordinate p).trans ?_
    have hpn : ‖p‖ < (3 / 4 : ℝ) := by
      simpa only [dist_zero_right] using Metric.mem_ball.mp hp
    exact hpn.le.trans (by norm_num)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans hA
  let D := fderiv ℝ v p
  have hproduct :
      HasFDerivAt (fun q => q i • v q) (ℓ p • D + ℓ.smulRight (v p)) p :=
    ℓ.hasFDerivAt.smul hv.hasFDerivAt
  rw [hproduct.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hM₀ hA₀) (fun q => ?_)
  change ‖ℓ p • D q + ℓ q • v p‖ ≤ (M + A) * ‖q‖
  have hDq : ‖D q‖ ≤ A * ‖q‖ :=
    (D.le_opNorm q).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have hVq : ‖ℓ q‖ * ‖v p‖ ≤ M * ‖q‖ := by
    rw [mul_comm ‖ℓ q‖ ‖v p‖]
    exact mul_le_mul hM (hcoordinate q) (norm_nonneg _) hM₀
  calc
    ‖ℓ p • D q + ℓ q • v p‖ ≤ ‖ℓ p • D q‖ + ‖ℓ q • v p‖ := norm_add_le _ _
    _ = ‖ℓ p‖ * ‖D q‖ + ‖ℓ q‖ * ‖v p‖ := by rw [norm_smul, norm_smul]
    _ ≤ A * ‖q‖ + M * ‖q‖ :=
      add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hp₁).trans hDq) hVq
    _ = (M + A) * ‖q‖ := by rw [add_mul, add_comm]

end Schauder
