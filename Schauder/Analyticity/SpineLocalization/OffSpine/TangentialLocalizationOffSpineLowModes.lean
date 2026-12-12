import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpine
import Schauder.Estimates.Superlinear.Interior.SuperlinearBaseChart

/-!
# Off-spine changes of variables for the low-mode equations
-/

namespace Schauder.Analyticity

open scoped BigOperators ContDiff Laplacian

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On the positive cylinder, multiplying the degree-one operator by
`r²` gives the normalized base differential operator. -/
theorem normalizedSuperlinearBase_eq_degreeOneOp_smul (k : ℕ)
    (u : Point n → E) {p : Point n} (hp : p.1 ≠ 0) :
    normalizedSuperlinearBase k u p = p.1 ^ 2 • degreeOneOp k u p := by
  have hCoeff : p.1 ^ 2 * (((k : ℝ) + 1) / p.1) = ((k : ℝ) + 1) * p.1 := by
    field_simp [hp]
  simp only [normalizedSuperlinearBase, degreeOneOp, smul_add, smul_smul, hCoeff]
  abel

private theorem normalizedSuperlinearBase_offSpine (k : ℕ)
    {u f : Point n → E} {p x : SpineBase n} {ρ : ℝ}
    (h₀ : 0 < superlinearRadius (spineBaseRadial n) p)
    (hr : 0 < superlinearRadius (spineBaseRadial n) (p + ρ • x))
    (hu : ContDiffAt ℝ 2 u (spineBaseChart n (p + ρ • x)))
    (h : normalizedSuperlinearBase k u (spineBaseChart n (p + ρ • x)) =
      f (spineBaseChart n (p + ρ • x))) :
    let T := fun X : SpineBase n => p + ρ • X
    let r := superlinearRadius (spineBaseRadial n) (T x)
    let w := fun X => u (spineBaseChart n (T X))
    Δ w x + ((((k : ℝ) + 1) * ρ) / r) • fderiv ℝ w x (spineBaseRadial n) =
      (ρ / r) ^ 2 • f (spineBaseChart n (T x)) := by
  intro T r w
  let A := spineBaseChart n
  have hz : ContDiffAt ℝ 2 (u ∘ A) (T x) :=
    hu.comp (T x) A.toContinuousLinearMap.contDiff.contDiffAt
  have hModel := (normalizedSuperlinearBase_spineBaseChart k u (T x) hu).trans h
  have hScaled := superlinear_offSpine_rescaled_equation
    (q := u ∘ A) (f := f ∘ A) (Aq := fun _ => 0) (k := (k : ℝ)) h₀ hr
    (hz.differentiableAt (by norm_num)) (by simpa only [Function.comp_apply, add_zero] using hModel)
  simpa only [T, r, w, A, Function.comp_apply, smul_zero, sub_zero] using hScaled

/-- On an off-spine ball the scaled degree-one source is multiplied by
`ρ² / r²`. -/
theorem degreeOneOp_offSpine_rescaled_equation (k : ℕ)
    {u f : Point n → E} {p x : SpineBase n} {ρ : ℝ}
    (h₀ : 0 < superlinearRadius (spineBaseRadial n) p)
    (hr : 0 < superlinearRadius (spineBaseRadial n) (p + ρ • x))
    (hu : ContDiffAt ℝ 2 u (spineBaseChart n (p + ρ • x)))
    (h : let y := spineBaseChart n (p + ρ • x)
      degreeOneOp k u y = (y.1 ^ 2)⁻¹ • f y) :
    let T := fun X : SpineBase n => p + ρ • X
    let r := superlinearRadius (spineBaseRadial n) (T x)
    let w := fun X => u (spineBaseChart n (T X))
    Δ w x + ((((k : ℝ) + 1) * ρ) / r) • fderiv ℝ w x (spineBaseRadial n) =
      (ρ / r) ^ 2 • f (spineBaseChart n (T x)) := by
  apply normalizedSuperlinearBase_offSpine k h₀ hr hu
  let y := spineBaseChart n (p + ρ • x)
  have hy : y.1 ≠ 0 := (show 0 < y.1 by
    simpa only [y, superlinearRadius_spineBase] using hr).ne'
  change normalizedSuperlinearBase k u y = f y
  change degreeOneOp k u y = (y.1 ^ 2)⁻¹ • f y at h
  rw [normalizedSuperlinearBase_eq_degreeOneOp_smul k u hy, h, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero _ hy), one_smul]

/-- On an off-spine ball the scaled translation source is multiplied by
`ρ² / r`. Its radial drift uses `k−1`. -/
theorem translationOp_offSpine_rescaled_equation (k : ℕ) (hk : 2 ≤ k)
    {u f : Point n → E} {p x : SpineBase n} {ρ : ℝ}
    (h₀ : 0 < superlinearRadius (spineBaseRadial n) p)
    (hr : 0 < superlinearRadius (spineBaseRadial n) (p + ρ • x))
    (hu : ContDiffAt ℝ 2 u (spineBaseChart n (p + ρ • x)))
    (h : let y := spineBaseChart n (p + ρ • x)
      translationOp k u y = y.1⁻¹ • f y) :
    let T := fun X : SpineBase n => p + ρ • X
    let r := superlinearRadius (spineBaseRadial n) (T x)
    let w := fun X => u (spineBaseChart n (T X))
    Δ w x + ((((k : ℝ) - 1) * ρ) / r) • fderiv ℝ w x (spineBaseRadial n) =
      (ρ ^ 2 / r) • f (spineBaseChart n (T x)) := by
  intro T r w
  let y := spineBaseChart n (T x)
  have hy : y.1 ≠ 0 := (show 0 < y.1 by
    simpa only [y, T, superlinearRadius_spineBase] using hr).ne'
  have hk' : (((k - 2 : ℕ) : ℝ) + 1) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk]
    norm_num
    ring
  have hOp : degreeOneOp (k - 2) u y = translationOp k u y := by
    simp only [degreeOneOp, translationOp, hk']
  have hRadial : y.1 ^ 2 * y.1⁻¹ = y.1 := by
    rw [pow_two, mul_assoc, mul_inv_cancel₀ hy, mul_one]
  have hModel : normalizedSuperlinearBase (k - 2) u y = y.1 • f y := by
    change translationOp k u y = y.1⁻¹ • f y at h
    rw [normalizedSuperlinearBase_eq_degreeOneOp_smul (k - 2) u hy, hOp, h, smul_smul, hRadial]
  have hScaled := normalizedSuperlinearBase_offSpine (k - 2)
    (f := fun y => y.1 • f y) h₀ hr hu hModel
  change Δ w x + (((((k - 2 : ℕ) : ℝ) + 1) * ρ) / r) •
    fderiv ℝ w x (spineBaseRadial n) = (ρ / r) ^ 2 • (y.1 • f y) at hScaled
  have hyr : y.1 = r := (superlinearRadius_spineBase (T x)).symm
  have hRadial' : (ρ / r) ^ 2 * r = ρ ^ 2 / r := by
    have hr' : r ≠ 0 := hr.ne'
    field_simp [hr']
  rw [hk', hyr, smul_smul, hRadial'] at hScaled
  exact hScaled

end Schauder.Analyticity
