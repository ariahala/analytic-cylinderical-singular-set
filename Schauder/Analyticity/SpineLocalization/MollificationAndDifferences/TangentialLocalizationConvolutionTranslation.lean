import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolution
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationWeakTranslation

/-!
# Tangential convolution in the translation-mode weak identity
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ContDiff

variable {n d : ℕ}

/-- Averaging translated data by a continuous tangential kernel preserves
the translation-mode identity on the smaller cylinder, for the same even
tests across the spine. -/
theorem translation_weak_on_tangentialConvolve (k : ℕ) (hk : 2 ≤ k)
    (ℓ : ℝ) (K : Vec n → ℝ) (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S)
    {z f : Point n → Vec d} (h : translation_weak_on k S z f)
    (hz : ContinuousOn z (cylinder n S)) (hf : ContinuousOn f (cylinder n S))
    (hzB : cylSup S z < ⊤) (hfB : cylSup S f < ⊤) :
    translation_weak_on k R (tangentialConvolve ℓ K z) (tangentialConvolve ℓ K f) := by
  intro φ hEven i
  let wZ (p : Point n) := translationOp k (fun x => φ x) p * p.1 ^ ((k : ℤ) - 1)
  let wF (p : Point n) := φ p * p.1 ^ ((k : ℤ) - 2)
  have hPowZ : ((k - 2 + 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hPowF : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
  have hφ₂ : ContDiff ℝ 2 (fun p => φ p) := φ.contDiff.of_le (by simp)
  have hOne : ContinuousOn (fun _ : Point n => (1 : ℝ)) (cylinder n R) :=
    continuous_const.continuousOn
  have hOneBound : ∀ p ∈ cylinder n R, ‖(1 : ℝ)‖ ≤ (1 : ℝ) := by
    intro p hp
    exact norm_one.le
  have hIntZ : IntegrableOn wZ (cylinder n R) := by
    simpa only [wZ, ← hPowZ, zpow_natCast, translationOp, smul_eq_mul, one_mul] using
      integrableOn_weightedModelTest (k - 2) ((k : ℝ) - 1) hOne hOneBound hφ₂
  have hIntF : IntegrableOn wF (cylinder n R) := by
    have hWeight : Continuous (fun p : Point n => φ p * p.1 ^ (k - 2)) :=
      φ.contDiff.continuous.mul (continuous_fst.pow _)
    simpa only [wF, ← hPowF, zpow_natCast, one_mul] using
      integrableOn_mul_of_cylinder_bound hOne hOneBound hWeight
  let L : Vec d →L[ℝ] ℝ := EuclideanSpace.proj i
  have hL (u : Vec d) : L u = u i := rfl
  simp only [mul_assoc]
  change (∫ p in cylinder n R, L (tangentialConvolve ℓ K z p) * wZ p) =
    ∫ p in cylinder n R, L (tangentialConvolve ℓ K f p) * wF p
  rw [setIntegral_tangentialConvolve_mul ℓ K hK hfit L hz hzB hIntZ,
    setIntegral_tangentialConvolve_mul ℓ K hK hfit L hf hfB hIntF]
  refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet ?_
  intro a ha
  have haNorm : ‖a‖ ≤ ℓ := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using ha
  have haFit : ‖a‖ + 1 * R ≤ S := by
    rw [one_mul]
    calc
      ‖a‖ + R ≤ ℓ + R := by gcongr
      _ ≤ S := hfit
  have hShift : translation_weak_on k R
      (fun p => z (spineRescale a 1 p)) (f ∘ spineRescale a 1) := by
    simpa only [inv_one, one_smul] using
      translation_weak_on_spineRescale k a zero_lt_one haFit h
  simpa only [wZ, wF, hL, mul_assoc, Function.comp_apply] using
    congrArg (fun x => K a * x) (hShift φ hEven i)

end Schauder.Analyticity
