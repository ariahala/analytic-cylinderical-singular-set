import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationOperators
import Schauder.LinkWeightedDerivatives

/-!
# Spinal rescaling of the weighted cylindrical jets

These are the cylindrical derivative arrays of the two low-mode blocks in
the fixed-domain estimate. The powers of the radial coordinate compensate
for the dilation factors in the derivatives.
-/

namespace Schauder.Analyticity

open scoped ContDiff

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The translation-mode gradient pulls back without a dilation factor. -/
theorem cylGradient_spineRescale (y₀ : Vec n) {ρ : ℝ} (hρ : ρ ≠ 0)
    {u : Point n → E} {p : Point n}
    (hu : DifferentiableAt ℝ u (spineRescale y₀ ρ p)) :
    cylGradient (fun q => ρ⁻¹ • u (spineRescale y₀ ρ q)) p =
      cylGradient u (spineRescale y₀ ρ p) := by
  apply PiLp.ext
  intro i
  change dirDeriv (coordDir n i) (fun q => ρ⁻¹ • u (spineRescale y₀ ρ q)) p =
    dirDeriv (coordDir n i) u (spineRescale y₀ ρ p)
  rw [dirDeriv_spineRescale_smul y₀ ρ ρ⁻¹ hu, inv_mul_cancel₀ hρ, one_smul]

/-- One radial weight compensates for the remaining second derivative
factor in the translation-mode Hessian. -/
theorem weightedHessian_spineRescale (y₀ : Vec n) {ρ : ℝ} (hρ : ρ ≠ 0)
    {u : Point n → E} {p : Point n}
    (hu : ContDiffAt ℝ 2 u (spineRescale y₀ ρ p)) :
    weightedHessian (fun q => ρ⁻¹ • u (spineRescale y₀ ρ q)) p =
      weightedHessian u (spineRescale y₀ ρ p) := by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  let v := coordDir n i
  let w := coordDir n j
  have hScale : ρ⁻¹ * ρ ^ 2 = ρ := by
    rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hρ, one_mul]
  change p.1 • dirDeriv v (dirDeriv w (fun q => ρ⁻¹ • u (spineRescale y₀ ρ q))) p =
    (ρ * p.1) • dirDeriv v (dirDeriv w u) (spineRescale y₀ ρ p)
  rw [dirDeriv_dirDeriv_spineRescale_smul y₀ ρ ρ⁻¹ hu, hScale, smul_smul, mul_comm p.1 ρ]

/-- The degree-one first derivative array uses one radial weight. -/
theorem rCylGradient_spineRescale (y₀ : Vec n) {ρ : ℝ} (_hρ : ρ ≠ 0)
    {u : Point n → E} {p : Point n}
    (hu : DifferentiableAt ℝ u (spineRescale y₀ ρ p)) :
    rCylGradient (u ∘ spineRescale y₀ ρ) p = rCylGradient u (spineRescale y₀ ρ p) := by
  apply PiLp.ext
  intro i
  have h := dirDeriv_spineRescale_smul y₀ ρ 1 hu (coordDir n i)
  simp only [one_smul, one_mul] at h
  change p.1 • dirDeriv (coordDir n i) (fun q => u (spineRescale y₀ ρ q)) p =
    (ρ * p.1) • dirDeriv (coordDir n i) u (spineRescale y₀ ρ p)
  rw [h, smul_smul, mul_comm p.1 ρ]

/-- The degree-one second derivative array uses two radial weights. -/
theorem rSqCylHessian_spineRescale (y₀ : Vec n) {ρ : ℝ} (_hρ : ρ ≠ 0)
    {u : Point n → E} {p : Point n}
    (hu : ContDiffAt ℝ 2 u (spineRescale y₀ ρ p)) :
    rSqCylHessian (u ∘ spineRescale y₀ ρ) p = rSqCylHessian u (spineRescale y₀ ρ p) := by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  let v := coordDir n i
  let w := coordDir n j
  have h := dirDeriv_dirDeriv_spineRescale_smul y₀ ρ 1 hu v w
  simp only [one_smul, one_mul] at h
  change p.1 • (p.1 • dirDeriv v (dirDeriv w (fun q => u (spineRescale y₀ ρ q))) p) =
    (ρ * p.1) • ((ρ * p.1) • dirDeriv v (dirDeriv w u) (spineRescale y₀ ρ p))
  rw [h]
  simp only [smul_smul]
  congr 1
  ring

end Schauder.Analyticity
