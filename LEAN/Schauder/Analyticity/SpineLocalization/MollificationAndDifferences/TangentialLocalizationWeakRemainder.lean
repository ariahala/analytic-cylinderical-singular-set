import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionDerivatives
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionDegreeOne
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionRemainder
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionTranslation
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationWeakSub

/-!
# Weak low-mode equations for the localization remainder
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ContDiff ENNReal

open private norm_mollifierIntegral_le from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionRemainder

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A normalized nonnegative tangential average controls the values on the
smaller cylinder by the original supremum. -/
theorem cylSup_tangentialConvolve_le {ℓ R S : ℝ} (K : Vec n → ℝ)
    (hK : Continuous K) (hP : ∀ a ∈ Metric.closedBall 0 ℓ, 0 ≤ K a)
    (hM : (∫ a in Metric.closedBall 0 ℓ, K a) = 1) (hfit : ℓ + R ≤ S)
    {u : Point n → E} (hu : ContinuousOn u (cylinder n S)) (hB : cylSup S u < ⊤) :
    cylSup R (tangentialConvolve ℓ K u) ≤ cylSup S u := by
  have hi : IntegrableOn K (Metric.closedBall 0 ℓ) :=
    hK.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  refine iSup_le fun p => ?_
  rw [← ENNReal.ofReal_toReal hB.ne]
  apply ENNReal.ofReal_le_ofReal
  exact norm_mollifierIntegral_le ℓ K (fun a => u (spineRescale a 1 p))
    hi (integrableOn_tangentialConvolve_integrand ℓ K hK hfit hu p.property) hP hM (fun a ha => by
      have hn : ‖a‖ ≤ ℓ := by simpa only [Metric.mem_closedBall, dist_zero_right] using ha
      have hm : spineRescale a 1 p ∈ cylinder n S :=
        mapsTo_spineRescale_cylinder a zero_lt_one (by linarith only [hn, hfit]) p.property
      exact norm_le_toReal_cylSup hB hm)

private theorem spineRescale_zero_one : spineRescale (0 : Vec n) 1 = id := by
  funext p
  exact Prod.ext (one_mul _) (by simp [spineRescale])

private theorem continuousOn_tangentialConvolve (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S)
    {u : Point n → E} (hu : ContinuousOn u (cylinder n S)) :
    ContinuousOn (tangentialConvolve ℓ K u) (cylinder n R) :=
  contDiffOn_zero.mp (contDiffOn_tangentialConvolve (m := 0)
    ℓ K (contDiff_zero.mpr hK) hfit (contDiffOn_zero.mpr hu))

private theorem cylSup_mono_of_subset {R S : ℝ} {u : Point n → E}
    (hSub : cylinder n R ⊆ cylinder n S) : cylSup R u ≤ cylSup S u :=
  iSup_le fun p => le_iSup_of_le ⟨p.val, hSub p.property⟩ le_rfl

/-- Subtracting a normalized tangential average preserves the weak
translation-mode equation on the cylinder where the shifts fit. -/
theorem translation_weak_on_tangentialRemainder {d : ℕ} (k : ℕ) (hk : 2 ≤ k)
    {ℓ R S : ℝ} (hℓ : 0 ≤ ℓ) (K : Vec n → ℝ) (hK : Continuous K)
    (hP : ∀ a ∈ Metric.closedBall 0 ℓ, 0 ≤ K a)
    (hM : (∫ a in Metric.closedBall 0 ℓ, K a) = 1) (hfit : ℓ + R ≤ S)
    {z f : Point n → Vec d} (h : translation_weak_on k S z f)
    (hz : ContinuousOn z (cylinder n S)) (hf : ContinuousOn f (cylinder n S))
    (hzB : cylSup S z < ⊤) (hfB : cylSup S f < ⊤) :
    translation_weak_on k R (z - tangentialConvolve ℓ K z) (f - tangentialConvolve ℓ K f) := by
  have hRS : R ≤ S := (le_add_of_nonneg_left hℓ).trans hfit
  have hSub : cylinder n R ⊆ cylinder n S :=
    prod_mono (Ioo_subset_Ioo le_rfl hRS) (Metric.ball_subset_ball hRS)
  have hId : ‖(0 : Vec n)‖ + 1 * R ≤ S := by simpa only [norm_zero, one_mul, zero_add] using hRS
  have hSmall : translation_weak_on k R z f := by
    simpa only [inv_one, one_smul, spineRescale_zero_one, id_eq, Function.comp_id] using
      translation_weak_on_spineRescale k (0 : Vec n) zero_lt_one hId h
  have hSmooth := translation_weak_on_tangentialConvolve k hk ℓ K hK hfit h hz hf hzB hfB
  exact translation_weak_on_sub k hk hSmall hSmooth
    (hz.mono hSub) (continuousOn_tangentialConvolve ℓ K hK hfit hz)
    (hf.mono hSub) (continuousOn_tangentialConvolve ℓ K hK hfit hf)
    ((cylSup_mono_of_subset hSub).trans_lt hzB) ((cylSup_tangentialConvolve_le K hK hP hM hfit hz hzB).trans_lt hzB)
    ((cylSup_mono_of_subset hSub).trans_lt hfB) ((cylSup_tangentialConvolve_le K hK hP hM hfit hf hfB).trans_lt hfB)

variable [CompleteSpace E]

/-- Subtracting a normalized tangential average preserves the weak
degree-one equation on the cylinder where the shifts fit. -/
theorem degree_one_weak_on_tangentialRemainder (k : ℕ) (hk : 1 ≤ k)
    {ℓ R S : ℝ} (hℓ : 0 ≤ ℓ) (K : Vec n → ℝ) (hK : Continuous K)
    (hP : ∀ a ∈ Metric.closedBall 0 ℓ, 0 ≤ K a)
    (hM : (∫ a in Metric.closedBall 0 ℓ, K a) = 1) (hfit : ℓ + R ≤ S)
    {z f : Point n → E} (h : degree_one_weak_on k S z f)
    (hz : ContinuousOn z (cylinder n S)) (hf : ContinuousOn f (cylinder n S))
    (hzB : cylSup S z < ⊤) (hfB : cylSup S f < ⊤) :
    degree_one_weak_on k R (z - tangentialConvolve ℓ K z) (f - tangentialConvolve ℓ K f) := by
  have hRS : R ≤ S := (le_add_of_nonneg_left hℓ).trans hfit
  have hSub : cylinder n R ⊆ cylinder n S :=
    prod_mono (Ioo_subset_Ioo le_rfl hRS) (Metric.ball_subset_ball hRS)
  have hId : ‖(0 : Vec n)‖ + 1 * R ≤ S := by simpa only [norm_zero, one_mul, zero_add] using hRS
  have hSmall : degree_one_weak_on k R z f := by
    simpa only [spineRescale_zero_one, Function.comp_id] using
      degree_one_weak_on_spineRescale k (0 : Vec n) zero_lt_one hId h
  have hSmooth := degree_one_weak_on_tangentialConvolve k hk ℓ K hK hfit h hz hf hzB hfB
  exact degree_one_weak_on_sub k hk hSmall hSmooth
    (hz.mono hSub) (continuousOn_tangentialConvolve ℓ K hK hfit hz)
    (hf.mono hSub) (continuousOn_tangentialConvolve ℓ K hK hfit hf)
    ((cylSup_mono_of_subset hSub).trans_lt hzB) ((cylSup_tangentialConvolve_le K hK hP hM hfit hz hzB).trans_lt hzB)
    ((cylSup_mono_of_subset hSub).trans_lt hfB) ((cylSup_tangentialConvolve_le K hK hP hM hfit hf hfB).trans_lt hfB)

end Schauder.Analyticity
