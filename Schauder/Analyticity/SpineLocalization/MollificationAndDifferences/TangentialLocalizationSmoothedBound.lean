import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolution
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationMollifier

/-!
# Uniform Hölder bounds for smoothed tangential differences
-/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem mem_kernelDifference_ball (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : ∀ a ∉ Metric.closedBall (0 : Vec n) ℓ, K a = 0)
    {a b : Vec n} (hab : K (a - b) ≠ K a) :
    a ∈ Metric.closedBall 0 (ℓ + ‖b‖) := by
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  have ha : a ∉ Metric.closedBall (0 : Vec n) ℓ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using
      ((le_add_of_nonneg_right (norm_nonneg b)).trans_lt h)
  have hab' : a - b ∉ Metric.closedBall (0 : Vec n) ℓ := by
    intro hm
    have hn : ‖a - b‖ ≤ ℓ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hm
    have hsum : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by simpa only [sub_add_cancel] using norm_add_le (a - b) b
    exact h.not_ge (hsum.trans (add_le_add_left hn _))
  exact hab ((hK _ hab').trans (hK _ ha).symm)

private theorem integrable_shifted_kernel_section (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : Continuous K) (hKs : ∀ a ∉ Metric.closedBall (0 : Vec n) ℓ, K a = 0)
    (b : Vec n) {R S : ℝ} (hfit : ℓ + ‖b‖ + R ≤ S)
    {u : Point n → E} (hu : ContinuousOn u (cylinder n S)) {p : Point n} (hp : p ∈ cylinder n R) :
    Integrable (fun a => K (a - b) • u (spineRescale a 1 p)) := by
  let D := Metric.closedBall (0 : Vec n) (ℓ + ‖b‖)
  have hmap : MapsTo (fun a : Vec n => spineRescale a 1 p) D (cylinder n S) := by
    intro a ha
    have hn : ‖a‖ ≤ ℓ + ‖b‖ := by simpa only [D, Metric.mem_closedBall, dist_zero_right] using ha
    exact mapsTo_spineRescale_cylinder a zero_lt_one (by linarith only [hn, hfit]) hp
  have hc : ContinuousOn (fun a => K (a - b) • u (spineRescale a 1 p)) D := by
    apply (hK.comp (continuous_id.sub continuous_const)).continuousOn.smul
    apply hu.comp _ hmap
    unfold spineRescale
    fun_prop
  refine (hc.integrableOn_compact (isCompact_closedBall _ _)).integrable_of_forall_notMem_eq_zero ?_
  intro a ha
  have hab : a - b ∉ Metric.closedBall (0 : Vec n) ℓ := by
    intro hab
    apply ha
    have hnorm : ‖a - b‖ ≤ ℓ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hab
    have hsum : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by simpa only [sub_add_cancel] using norm_add_le (a - b) b
    simpa only [D, Metric.mem_closedBall, dist_zero_right] using hsum.trans (add_le_add_left hnorm _)
  rw [hKs _ hab, zero_smul]

/-- Moving the signed difference onto the kernel only uses a collar of width
`ℓ + ‖t • v‖` around the evaluation point. -/
theorem tangentialConvolve_diffQuot_eq_movedKernel (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : Continuous K) (hKs : ∀ a ∉ Metric.closedBall (0 : Vec n) ℓ, K a = 0)
    (t : ℝ) (v : Vec n) {R S : ℝ} (hfit : ℓ + ‖t • v‖ + R ≤ S)
    {u : Point n → E} (hu : ContinuousOn u (cylinder n S)) {p : Point n} (hp : p ∈ cylinder n R) :
    tangentialConvolve ℓ K (tangentialDiffQuot t v u) p =
      ∫ a, (t⁻¹ * (K (a - t • v) - K a)) • u (spineRescale a 1 p) := by
  have hbase := integrable_shifted_kernel_section ℓ K hK hKs 0
    (by simpa only [norm_zero, add_zero] using
      (show ℓ + R ≤ S by linarith only [hfit, norm_nonneg (t • v)])) hu hp
  have hshift := integrable_shifted_kernel_section ℓ K hK hKs (t • v) hfit hu hp
  rw [tangentialConvolve_eq_integral ℓ K hKs]
  have hcomm (a : Vec n) : spineRescale (t • v) 1 (spineRescale a 1 p) =
      spineRescale (a + t • v) 1 p := by
    simp only [spineRescale, one_mul, one_smul]
    rw [add_left_comm, add_assoc]
  simpa only [zero_add, sub_zero, tangentialDiffQuot, hcomm] using
    integral_smul_tangentialDifference_eq K (fun a => u (spineRescale a 1 p)) 0 v t
      (by simpa only [zero_add, sub_zero] using hbase) (by simpa only [zero_add] using hshift)

/-- Size and increment bounds for the smoothed quotient have the same kernel
factor, since applying the same axial shift preserves the joint distance. -/
theorem cylHolder_tangentialConvolve_diffQuot_le (α : ℝ≥0) (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : ContDiff ℝ 1 K) (hKs : ∀ a ∉ Metric.closedBall (0 : Vec n) ℓ, K a = 0)
    (t : ℝ) (v : Vec n) {R S : ℝ} (hfit : ℓ + ‖t • v‖ + R ≤ S)
    {u : Point n → E} (hu : ContinuousOn u (cylinder n S)) (A B : ℝ≥0)
    (hA : ∀ p ∈ cylinder n S, ‖u p‖ ≤ (A : ℝ))
    (hB : ∀ p ∈ cylinder n S, ∀ q ∈ cylinder n S,
      ‖u p - u q‖ ≤ (B : ℝ) * jointDist p q ^ (α : ℝ)) :
    cylHolder α R (tangentialConvolve ℓ K (tangentialDiffQuot t v u)) ≤
      ENNReal.ofReal (‖v‖ * ∫ a, ‖fderiv ℝ K a‖) * ((A + B : ℝ≥0) : ℝ≥0∞) := by
  have hkcomp : HasCompactSupport K :=
    isCompact_closedBall (0 : Vec n) ℓ |>.of_isClosed_subset (isClosed_tsupport K)
      (closure_minimal (fun a ha => by by_contra h; exact ha (hKs a h)) Metric.isClosed_closedBall)
  have hKi : Integrable K (volume : Measure (Vec n)) :=
    hK.continuous.integrable_of_hasCompactSupport hkcomp
  let L : ℝ≥0 := ⟨‖v‖ * ∫ a, ‖fderiv ℝ K a‖, mul_nonneg (norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _)⟩
  let D (a : Vec n) := t⁻¹ * (K (a - t • v) - K a)
  have hi {p : Point n} (hp : p ∈ cylinder n R) :
      Integrable (fun a => D a • u (spineRescale a 1 p)) := by
    have hb := integrable_shifted_kernel_section ℓ K hK.continuous hKs 0
      (by simpa only [norm_zero, add_zero] using
        (show ℓ + R ≤ S by linarith only [hfit, norm_nonneg (t • v)])) hu hp
    have ht := integrable_shifted_kernel_section ℓ K hK.continuous hKs (t • v) hfit hu hp
    have hb' : Integrable (fun a => K a • u (spineRescale a 1 p)) :=
      by simpa only [sub_zero] using hb
    have hdiff : Integrable (fun a =>
      K (a - t • v) • u (spineRescale a 1 p) - K a • u (spineRescale a 1 p)) := ht.sub' hb'
    have hscaled : Integrable (fun a => t⁻¹ •
      (K (a - t • v) • u (spineRescale a 1 p) - K a • u (spineRescale a 1 p))) :=
      Integrable.smul t⁻¹ hdiff
    simpa only [D, mul_smul, sub_smul] using hscaled
  have hm {a : Vec n} (ha : K (a - t • v) ≠ K a) {p : Point n} (hp : p ∈ cylinder n R) :
      spineRescale a 1 p ∈ cylinder n S := by
    have hn := mem_kernelDifference_ball ℓ K hKs ha
    rw [Metric.mem_closedBall, dist_zero_right] at hn
    exact mapsTo_spineRescale_cylinder a zero_lt_one (by linarith only [hn, hfit]) hp
  have hL : (∫ a, ‖D a‖) ≤ (L : ℝ) := integral_norm_kernelDifference_le K hK hkcomp v t
  have hEq {p : Point n} (hp : p ∈ cylinder n R) :
      tangentialConvolve ℓ K (tangentialDiffQuot t v u) p = ∫ a, D a • u (spineRescale a 1 p) :=
    tangentialConvolve_diffQuot_eq_movedKernel ℓ K hK.continuous hKs t v hfit hu hp
  have h := cylHolder_le_of_pointwise α R (tangentialConvolve ℓ K (tangentialDiffQuot t v u))
    (L * A) (L * B) (fun p hp => by
      rw [hEq hp, NNReal.coe_mul]
      exact (norm_integral_kernelDifference_smul_le K _ v t A hKi
        (fun a ha => hA _ (hm ha hp))).trans (mul_le_mul_of_nonneg_right hL A.coe_nonneg))
    (fun p hp q hq => by
      rw [hEq hp, hEq hq, ← integral_sub (hi hp) (hi hq), NNReal.coe_mul]
      simp only [← smul_sub]
      rw [mul_assoc]
      refine (norm_integral_kernelDifference_smul_le K _ v t _ hKi ?_).trans
        (mul_le_mul_of_nonneg_right hL (mul_nonneg B.coe_nonneg
          (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _)))
      intro a ha
      simpa only [jointDist_spineRescale a zero_le_one, one_mul] using hB _ (hm ha hp) _ (hm ha hq))
  have hLC : ENNReal.ofReal (‖v‖ * ∫ a, ‖fderiv ℝ K a‖) = (L : ℝ≥0∞) := by
    change ENNReal.ofReal (L : ℝ) = _
    exact ENNReal.ofReal_coe_nnreal
  rw [hLC]
  simpa only [← mul_add, ENNReal.coe_mul] using h

end Schauder.Analyticity
