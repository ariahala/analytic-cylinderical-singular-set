import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolution
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuot
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationWeakDegreeOne

/-!
# Tangential convolution of the weak degree-one equation
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ContDiff

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Averaging tangential translates preserves the degree-one weak equation
on the smaller cylinder, including for tests that meet the spine. -/
theorem degree_one_weak_on_tangentialConvolve (k : ℕ) (hk : 1 ≤ k)
    (ℓ : ℝ) (K : Vec n → ℝ) (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S)
    {z f : Point n → E} (h : degree_one_weak_on k S z f)
    (hz : ContinuousOn z (cylinder n S)) (hf : ContinuousOn f (cylinder n S))
    (hzB : cylSup S z < ⊤) (hfB : cylSup S f < ⊤) :
    degree_one_weak_on k R (tangentialConvolve ℓ K z) (tangentialConvolve ℓ K f) := by
  intro φ hEven L
  let g (p : Point n) := degreeOneOp k (fun x => φ x) p * p.1 ^ (k + 1)
  let j (p : Point n) := φ p * p.1 ^ ((k : ℤ) - 1)
  have hφ : ContDiff ℝ 2 (fun p => φ p) := φ.contDiff.of_le (by simp)
  have hc : ContinuousOn (fun _ : Point n => (1 : ℝ)) (cylinder n R) := continuousOn_const
  have hB : ∀ p ∈ cylinder n R, ‖(1 : ℝ)‖ ≤ 1 := fun _ _ => by simp only [norm_one, le_refl]
  have hg : IntegrableOn g (cylinder n R) := by
    simpa only [g, degreeOneOp, smul_eq_mul, one_mul] using
      integrableOn_weightedModelTest k ((k : ℝ) + 1) hc hB hφ
  have hj : IntegrableOn j (cylinder n R) := by
    have hExp : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
    have hWeight : Continuous (fun p : Point n => φ p * p.1 ^ (k - 1)) :=
      φ.continuous.mul (continuous_fst.pow (k - 1))
    simpa only [j, hExp, zpow_natCast, one_mul] using
      integrableOn_mul_of_cylinder_bound hc hB hWeight
  simp only [mul_assoc]
  change (∫ p in cylinder n R, L (tangentialConvolve ℓ K z p) * g p) =
    ∫ p in cylinder n R, L (tangentialConvolve ℓ K f p) * j p
  rw [setIntegral_tangentialConvolve_mul ℓ K hK hfit L hz hzB hg,
    setIntegral_tangentialConvolve_mul ℓ K hK hfit L hf hfB hj]
  apply setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
  intro a ha
  have haBound : ‖a‖ ≤ ℓ := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using ha
  have hfitA : ‖a‖ + 1 * R ≤ S := by
    rw [one_mul]
    exact (add_le_add haBound (le_refl R)).trans hfit
  have hShift : degree_one_weak_on k R (z ∘ spineRescale a 1) (f ∘ spineRescale a 1) :=
    degree_one_weak_on_spineRescale k a zero_lt_one hfitA h
  apply congrArg (fun x : ℝ => K a * x)
  simpa only [g, j, Function.comp_apply, mul_assoc] using hShift φ hEven L

end Schauder.Analyticity
