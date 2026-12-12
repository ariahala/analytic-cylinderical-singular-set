import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationNorms
import Schauder.MinimalFixedEstimate

/-!
# Mixed block norms for localization at arbitrary radii
-/

namespace Schauder.Analyticity

open Set
open scoped ENNReal NNReal

variable {l d k n s : ℕ} {Γ : Set (Vec d)}

/-- Sum of the three source norms with the same scale on their Hölder increments. -/
noncomputable def cylMinimalYOn (A : LinkAtlas l Γ) (k : ℕ) (α : ℝ≥0)
    (ρ : ℝ) (D : Set (Point n)) (fH : Point n → LinkSobolev A s)
    (f0 : Point n → Vec d) (f1 : Point n → ↥(linkDegreeOneSubspace A k)) : ℝ≥0∞ :=
  cylScaledHolderOn α ρ D fH + cylScaledHolderOn α ρ D f0 + cylScaledHolderOn α ρ D f1

/-- The eight norms in the mixed weighted solution seminorm. The angular
tensor arguments are the witnesses in `has_cone_angular_blocks`. -/
noncomputable def cylMinimalXOn (A : LinkAtlas l Γ) (k : ℕ) (α : ℝ≥0)
    (ρ : ℝ) (D : Set (Point n)) (zH : Point n → LinkSobolev A s)
    (z0 : Point n → Vec d) (z1 : Point n → ↥(linkDegreeOneSubspace A k))
    (U : Point n → LinkTensorSobolev A 1 s)
    (M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
    (H : Point n → LinkTensorSobolev A 2 s) : ℝ≥0∞ :=
  cylScaledHolderOn α ρ D (fun p => p.1⁻¹ • zH p) +
    cylScaledHolderOn α ρ D (fun p => WithLp.toLp 2 (cylGradient zH p, U p)) +
    cylScaledHolderOn α ρ D (fun p => WithLp.toLp 2 (weightedHessian zH p,
      WithLp.toLp 2 (M p, WithLp.toLp 2 (M p, H p)))) +
    cylScaledHolderOn α ρ D (cylGradient z0) +
    cylScaledHolderOn α ρ D (weightedHessian z0) +
    cylScaledHolderOn α ρ D z1 +
    cylScaledHolderOn α ρ D (rCylGradient z1) +
    cylScaledHolderOn α ρ D (rSqCylHessian z1)

/-- At unit Hölder scale, a scaled norm on a cylinder is the cylinder Hölder norm. -/
theorem cylScaledHolderOn_one_cylinder {E : Type*} [NormedAddCommGroup E]
    (α : ℝ≥0) (R : ℝ) (u : Point n → E) :
    cylScaledHolderOn α 1 (cylinder n R) u = cylHolder α R u := by
  simp only [cylScaledHolderOn, cylSupOn, cylHolder, cylSup, Real.one_rpow,
    ENNReal.ofReal_one, one_mul]

end Schauder.Analyticity
