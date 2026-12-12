import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceTrial
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxMixedNorm

/-! # The manuscript mixed seminorm on smooth three-mode trials -/
namespace Schauder.Analyticity.SimonTranslationTrial

open scoped ENNReal NNReal
noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {R : ℝ} (T : SimonTranslationTrial A hs k n R)

/-- The angular gradient of the divided height in the cone gradient. -/
def angularGradient (s : ℕ) (p : Point n) :=
  linkTensorDerivativeCLM A hs 1 s (T.lift (s+1) p)

/-- The mixed entries of the cone Hessian, indexed by radial and spine directions. -/
def mixedHessian (s : ℕ) (p : Point n) : PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s) :=
  WithLp.toLp 2 (fun j => linkTensorDerivativeCLM A hs 1 s (T.weightedGradient (s+1) p j))

/-- The angular Hessian of the divided height with the radial metric term. -/
def angularHessian (s : ℕ) (p : Point n) :=
  linkTensorDerivativeCLM A hs 2 s (T.lift (s+2) p) +
    metricLinkTensorCLM A hs s (dirDeriv (radialDir n) (T.sobolevHeight s) p)

/-- The eight-term mixed solution seminorm with the trial's geometric angular blocks. -/
def mixedSeminorm (s : ℕ) (α : ℝ≥0) : ℝ≥0∞ :=
  cylMinimalXOn A k α 1 (cylinder n R) (T.sobolevHeight s) T.center T.label
    (T.angularGradient s) (T.mixedHessian s) (T.angularHessian s)

/-- The same mixed seminorm of the difference of two trials on one cylinder. -/
def mixedDifference (S : SimonTranslationTrial A hs k n R) (s : ℕ) (α : ℝ≥0) : ℝ≥0∞ :=
  cylMinimalXOn A k α 1 (cylinder n R) (T.sobolevHeight s - S.sobolevHeight s)
    (T.center - S.center) (T.label - S.label) (T.angularGradient s - S.angularGradient s)
    (T.mixedHessian s - S.mixedHessian s) (T.angularHessian s - S.angularHessian s)

private theorem zero_dirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : Point n) :
    dirDeriv v (0 : Point n → E) = 0 := by
  funext p
  simp [dirDeriv]

private theorem zero_gradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Point n) :
    cylGradient (0 : Point n → E) p = 0 := by
  simp only [cylGradient,zero_dirDeriv,Pi.zero_apply]
  rfl

private theorem zero_hessian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Point n) :
    weightedHessian (0 : Point n → E) p = 0 := by
  simp only [weightedHessian,zero_dirDeriv,Pi.zero_apply,smul_zero]
  rfl

private theorem toLp_zero_pair {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] :
    WithLp.toLp 2 ((0:X),(0:Y)) = (0 : WithLp 2 (X × Y)) := rfl

theorem mixedDifference_self (s : ℕ) (α : ℝ≥0) : T.mixedDifference T s α = 0 := by
  simp [mixedDifference,cylMinimalXOn,cylScaledHolderOn,cylSupOn,rCylGradient,rSqCylHessian,
    zero_gradient,zero_hessian,toLp_zero_pair]

end
end Schauder.Analyticity.SimonTranslationTrial
