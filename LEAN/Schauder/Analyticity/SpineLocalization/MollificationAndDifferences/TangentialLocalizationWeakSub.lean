import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuotDegreeOne
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationWeakTranslation

/-!
# Subtraction in the weak low-mode equations
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ContDiff

open private integrableOn_degreeOneOp_test integrableOn_degreeOneSource_test
  from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuotDegreeOne

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem scalar_section_data {R : ℝ} (L : E →L[ℝ] ℝ) {u : Point n → E}
    (hu : ContinuousOn u (cylinder n R)) (hB : cylSup R u < ⊤) :
    ContinuousOn (fun p => L (u p)) (cylinder n R) ∧
      ∀ p ∈ cylinder n R, ‖L (u p)‖ ≤ ‖L‖ * (cylSup R u).toReal := by
  refine ⟨L.continuous.comp_continuousOn hu, fun p hp => ?_⟩
  exact (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_le_toReal_cylSup hB hp) (norm_nonneg _))

private theorem setIntegral_scalar_sub {R : ℝ} (L : E →L[ℝ] ℝ)
    {u v : Point n → E} {g w : Point n → ℝ}
    (hu : IntegrableOn (fun p => L (u p) * g p * w p) (cylinder n R))
    (hv : IntegrableOn (fun p => L (v p) * g p * w p) (cylinder n R)) :
    (∫ p in cylinder n R, L (u p - v p) * g p * w p) =
      (∫ p in cylinder n R, L (u p) * g p * w p) -
        ∫ p in cylinder n R, L (v p) * g p * w p := by
  rw [← integral_sub hu hv]
  apply integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [map_sub, sub_mul]

/-- Two bounded solutions of the weak degree-one identity can be subtracted
on the full cylinder, including for even tests through the spine. -/
theorem degree_one_weak_on_sub (k : ℕ) (hk : 1 ≤ k) {R : ℝ}
    {z z' f f' : Point n → E}
    (h : degree_one_weak_on k R z f) (h' : degree_one_weak_on k R z' f')
    (hz : ContinuousOn z (cylinder n R)) (hz' : ContinuousOn z' (cylinder n R))
    (hf : ContinuousOn f (cylinder n R)) (hf' : ContinuousOn f' (cylinder n R))
    (hzB : cylSup R z < ⊤) (hzB' : cylSup R z' < ⊤)
    (hfB : cylSup R f < ⊤) (hfB' : cylSup R f' < ⊤) :
    degree_one_weak_on k R (z - z') (f - f') := by
  intro φ hEven L
  have intZ {u : Point n → E} (hu : ContinuousOn u (cylinder n R)) (hB : cylSup R u < ⊤) :=
    integrableOn_degreeOneOp_test k (scalar_section_data L hu hB).1 (scalar_section_data L hu hB).2 φ
  have intF {u : Point n → E} (hu : ContinuousOn u (cylinder n R)) (hB : cylSup R u < ⊤) :=
    integrableOn_degreeOneSource_test k hk (scalar_section_data L hu hB).1 (scalar_section_data L hu hB).2 φ
  simp only [Pi.sub_apply]
  rw [setIntegral_scalar_sub L (intZ hz hzB) (intZ hz' hzB'),
    setIntegral_scalar_sub L (intF hf hfB) (intF hf' hfB'), h φ hEven L, h' φ hEven L]

/-- Two bounded solutions of the weak translation identity can be
subtracted under the same even tests. -/
theorem translation_weak_on_sub {d : ℕ} (k : ℕ) (hk : 2 ≤ k) {R : ℝ}
    {z z' f f' : Point n → Vec d}
    (h : translation_weak_on k R z f) (h' : translation_weak_on k R z' f')
    (hz : ContinuousOn z (cylinder n R)) (hz' : ContinuousOn z' (cylinder n R))
    (hf : ContinuousOn f (cylinder n R)) (hf' : ContinuousOn f' (cylinder n R))
    (hzB : cylSup R z < ⊤) (hzB' : cylSup R z' < ⊤)
    (hfB : cylSup R f < ⊤) (hfB' : cylSup R f' < ⊤) :
    translation_weak_on k R (z - z') (f - f') := by
  intro φ hEven i
  let L : Vec d →L[ℝ] ℝ := EuclideanSpace.proj i
  have hφ : ContDiff ℝ 2 (fun p => φ p) := φ.contDiff.of_le (by simp)
  have hZexp : ((k - 2 + 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hFexp : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
  have intZ {u : Point n → Vec d} (hu : ContinuousOn u (cylinder n R)) (hB : cylSup R u < ⊤) :
      IntegrableOn (fun p => L (u p) * translationOp k (fun x => φ x) p * p.1 ^ ((k : ℤ) - 1))
        (cylinder n R) := by
    obtain ⟨hc, hb⟩ := scalar_section_data L hu hB
    simpa only [← hZexp, zpow_natCast, translationOp, smul_eq_mul] using
      integrableOn_weightedModelTest (k - 2) ((k : ℝ) - 1) hc hb hφ
  have intF {u : Point n → Vec d} (hu : ContinuousOn u (cylinder n R)) (hB : cylSup R u < ⊤) :
      IntegrableOn (fun p => L (u p) * φ p * p.1 ^ ((k : ℤ) - 2)) (cylinder n R) := by
    obtain ⟨hc, hb⟩ := scalar_section_data L hu hB
    have hw : Continuous (fun p : Point n => φ p * p.1 ^ (k - 2)) :=
      φ.continuous.mul (continuous_fst.pow (k - 2))
    simpa only [← hFexp, zpow_natCast, mul_assoc] using
      integrableOn_mul_of_cylinder_bound hc hb hw
  change (∫ p in cylinder n R, L (z p - z' p) *
    translationOp k (fun x => φ x) p * p.1 ^ ((k : ℤ) - 1)) =
    ∫ p in cylinder n R, L (f p - f' p) * φ p * p.1 ^ ((k : ℤ) - 2)
  rw [setIntegral_scalar_sub L (intZ hz hzB) (intZ hz' hzB'),
    setIntegral_scalar_sub L (intF hf hfB) (intF hf' hfB')]
  exact congrArg₂ (· - ·) (h φ hEven i) (h' φ hEven i)

end Schauder.Analyticity
