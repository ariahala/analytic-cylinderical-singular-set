import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialTrial
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationRemainderSystem
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedArguments

/-! # Restriction of the stationary equations and their finite-difference norms -/

namespace Schauder.Analyticity
open Set
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxRecDepth 1800
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1400000

variable {l d n k s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {r R S : ℝ}

open private spineRescale_zero_one cylSup_mono_of_subset from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationWeakRemainder

/-- Both weak equations restrict to any smaller concentric cylinder. -/
theorem MinimalLinearSystemOn.mono_radius
    {zH fH : Point n → LinkSobolev A s} {z₀ f₀ : Point n → Vec d}
    {z₁ f₁ : Point n → ↥(linkDegreeOneSubspace A k)}
    (h : MinimalLinearSystemOn A k S zH fH z₀ f₀ z₁ f₁) (hRS : R ≤ S) :
    MinimalLinearSystemOn A k R zH fH z₀ f₀ z₁ f₁ := by
  have sub : cylinder n R ⊆ cylinder n S :=
    prod_mono (Ioo_subset_Ioo le_rfl hRS) (Metric.ball_subset_ball hRS)
  have fit : ‖(0 : Vec n)‖ + 1 * R ≤ S := by simpa using hRS
  exact ⟨fun p hp => h.high p (sub hp), h.highSmooth.mono sub,
    (cylSup_mono_of_subset sub).trans_lt h.highBound, h.translationSmooth.mono sub,
    (cylSup_mono_of_subset sub).trans_lt h.translationBound, h.degreeOneSmooth.mono sub,
    (cylSup_mono_of_subset sub).trans_lt h.degreeOneBound, fun p hp => h.highEquation p (sub hp),
    fun p hp => h.translationEquation p (sub hp), fun p hp => h.degreeOneEquation p (sub hp),
    by simpa only [inv_one,one_smul,spineRescale_zero_one,id_eq,Function.comp_id] using
         translation_weak_on_spineRescale k (0 : Vec n) zero_lt_one fit h.translationWeak,
    by simpa only [spineRescale_zero_one,Function.comp_id] using
         degree_one_weak_on_spineRescale k (0 : Vec n) zero_lt_one fit h.degreeOneWeak⟩

theorem cylMinimalYOn_mono_radius (A : LinkAtlas l Γ) (k : ℕ) (α : ℝ≥0) (hRS : R ≤ S)
    (fH : Point n → LinkSobolev A s) (f₀ : Point n → Vec d)
    (f₁ : Point n → ↥(linkDegreeOneSubspace A k)) :
    cylMinimalYOn A k α 1 (cylinder n R) fH f₀ f₁ ≤ cylMinimalYOn A k α 1 (cylinder n S) fH f₀ f₁ := by
  simp only [cylMinimalYOn,cylScaledHolderOn_one_cylinder]
  exact add_le_add (add_le_add (cylHolder_mono_radius α hRS _) (cylHolder_mono_radius α hRS _))
    (cylHolder_mono_radius α hRS _)

namespace SimonWeakTranslationTrial

/-- The full eight-term norm of one signed tangential difference of the chosen fields. -/
def differenceNorm (T : SimonWeakTranslationTrial A k n s S) (α : ℝ≥0) (t : ℝ) (e : Vec n) (r : ℝ) : ℝ≥0∞ :=
  cylMinimalXOn A k α 1 (cylinder n r) (tangentialDiffQuot t e T.height)
    (tangentialDiffQuot t e T.center) (tangentialDiffQuot t e T.label)
    (tangentialDiffQuot t e T.angularGradient) (tangentialDiffQuot t e T.mixedHessian)
    (tangentialDiffQuot t e T.angularHessian)

theorem differenceNorm_mono (T : SimonWeakTranslationTrial A k n s S) (α : ℝ≥0)
    (t : ℝ) (e : Vec n) (h : r ≤ R) : T.differenceNorm α t e r ≤ T.differenceNorm α t e R := by
  simp only [differenceNorm,cylMinimalXOn,cylScaledHolderOn_one_cylinder]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (cylHolder_mono_radius α h _) (cylHolder_mono_radius α h _)) (cylHolder_mono_radius α h _)) (cylHolder_mono_radius α h _)) (cylHolder_mono_radius α h _)) (cylHolder_mono_radius α h _)) (cylHolder_mono_radius α h _)) (cylHolder_mono_radius α h _)

theorem cylHolder_diffQuot_mixedArguments_le (T : SimonWeakTranslationTrial A k n s S)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (α : ℝ≥0) (t : ℝ) (e : Vec n) (fit : ‖t • e‖ + R ≤ S) :
    cylHolder α R (tangentialDiffQuot t e T.mixedArguments) ≤ T.differenceNorm α t e R :=
  (cylHolder_congr α R (fun _ hp => (T.mixedArguments_diffQuotTrial hs t e fit hp).symm)).trans_le
    ((T.diffQuotTrial hs t e fit).cylHolder_mixedArguments_le α)

end SimonWeakTranslationTrial
end
end Schauder.Analyticity
