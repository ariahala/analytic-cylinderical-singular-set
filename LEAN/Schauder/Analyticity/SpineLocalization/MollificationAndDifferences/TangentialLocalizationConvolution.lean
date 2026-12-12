import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuot

/-!
# Tangential convolution and the weak scalar pairings
-/

namespace Schauder.Analyticity

open Filter MeasureTheory Set

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Average the axial translates of `u` against a kernel on the closed
ball of radius `ℓ`. The radial coordinate stays fixed. -/
noncomputable def tangentialConvolve (ℓ : ℝ) (K : Vec n → ℝ)
    (u : Point n → E) (p : Point n) : E :=
  ∫ a in Metric.closedBall (0 : Vec n) ℓ, K a • u (spineRescale a 1 p)

/-- For a kernel vanishing off its ball, the restricted average is the
usual integral over the full spine space. -/
theorem tangentialConvolve_eq_integral (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : ∀ a ∉ Metric.closedBall (0 : Vec n) ℓ, K a = 0)
    (u : Point n → E) (p : Point n) :
    tangentialConvolve ℓ K u p = ∫ a, K a • u (spineRescale a 1 p) := by
  unfold tangentialConvolve
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro a ha
  rw [hK a ha, zero_smul]

private theorem continuous_spineShift_pair :
    Continuous (fun q : Vec n × Point n => spineRescale q.1 1 q.2) := by
  simp only [spineRescale, one_mul, one_smul]
  exact continuous_snd.fst.prodMk (continuous_fst.add continuous_snd.snd)

private theorem mapsTo_spineShift_pair {ℓ R S : ℝ} (hfit : ℓ + R ≤ S) :
    MapsTo (fun q : Vec n × Point n => spineRescale q.1 1 q.2)
      (Metric.closedBall 0 ℓ ×ˢ cylinder n R) (cylinder n S) := by
  intro q hq
  have ha : ‖q.1‖ ≤ ℓ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hq.1
  have hFit : ‖q.1‖ + 1 * R ≤ S := by
    rw [one_mul]
    calc
      ‖q.1‖ + R ≤ ℓ + R := by gcongr
      _ ≤ S := hfit
  exact mapsTo_spineRescale_cylinder q.1 zero_lt_one hFit hq.2

/-- For a point in the smaller cylinder, all shifts in the kernel ball lie
in the data cylinder. Continuity there gives an integrable convolution slice. -/
theorem integrableOn_tangentialConvolve_integrand (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S)
    {u : Point n → E} (hu : ContinuousOn u (cylinder n S))
    {p : Point n} (hp : p ∈ cylinder n R) :
    IntegrableOn (fun a => K a • u (spineRescale a 1 p)) (Metric.closedBall 0 ℓ) := by
  have hshift : Continuous (fun a : Vec n => spineRescale a 1 p) :=
    continuous_spineShift_pair.comp (continuous_id.prodMk continuous_const)
  have hmap : MapsTo (fun a : Vec n => spineRescale a 1 p)
      (Metric.closedBall 0 ℓ) (cylinder n S) := by
    intro a ha
    exact (mapsTo_spineShift_pair (n := n) hfit) (x := (a, p)) ⟨ha, hp⟩
  have hC : ContinuousOn (fun a => K a • u (spineRescale a 1 p))
      (Metric.closedBall 0 ℓ) := hK.continuousOn.smul (hu.comp hshift.continuousOn hmap)
  exact hC.integrableOn_compact (isCompact_closedBall _ _)

private theorem integrable_tangentialConvolve_pairing_product (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S)
    (L : E →L[ℝ] ℝ) {u : Point n → E}
    (hu : ContinuousOn u (cylinder n S)) (huB : cylSup S u < ⊤)
    {w : Point n → ℝ} (hw : IntegrableOn w (cylinder n R)) :
    Integrable (fun q : Vec n × Point n =>
      K q.1 * L (u (spineRescale q.1 1 q.2)) * w q.2)
      ((volume.restrict (Metric.closedBall 0 ℓ)).prod (volume.restrict (cylinder n R))) := by
  let A := Metric.closedBall (0 : Vec n) ℓ
  let D := cylinder n R
  let μ : Measure (Vec n) := volume.restrict A
  let ν : Measure (Point n) := volume.restrict D
  let B := ‖L‖ * (cylSup S u).toReal
  let f (q : Vec n × Point n) := K q.1 * L (u (spineRescale q.1 1 q.2))
  have hrect : MeasurableSet (A ×ˢ D) :=
    Metric.isClosed_closedBall.measurableSet.prod (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet)
  have hprod : μ.prod ν = ((volume : Measure (Vec n)).prod (volume : Measure (Point n))).restrict
      (A ×ˢ D) := Measure.prod_restrict _ _
  have hfcont : ContinuousOn f (A ×ˢ D) :=
    (hK.comp continuous_fst).continuousOn.mul
      (L.continuous.comp_continuousOn
        (hu.comp continuous_spineShift_pair.continuousOn (mapsTo_spineShift_pair hfit)))
  have hfm : AEStronglyMeasurable f (μ.prod ν) := by
    rw [hprod]
    exact hfcont.aestronglyMeasurable hrect
  have hwm : AEStronglyMeasurable (fun q : Vec n × Point n => w q.2) (μ.prod ν) :=
    hw.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hKi : Integrable K μ := hK.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hmajorant : Integrable (fun q : Vec n × Point n => (‖K q.1‖ * B) * ‖w q.2‖)
      (μ.prod ν) := (hKi.norm.mul_const B).mul_prod hw.norm
  have hmem : ∀ᵐ q ∂μ.prod ν, q ∈ A ×ˢ D := by
    rw [hprod]
    exact ae_restrict_mem hrect
  refine hmajorant.mono' (hfm.mul hwm) ?_
  filter_upwards [hmem] with q hq
  have hmap := mapsTo_spineShift_pair hfit hq
  change ‖K q.1 * L (u (spineRescale q.1 1 q.2)) * w q.2‖ ≤ (‖K q.1‖ * B) * ‖w q.2‖
  simp only [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_le_toReal_cylSup huB hmap) (norm_nonneg _))

/-- Moving tangential convolution across a weak pairing averages the
pairings of the original field at axial translates. -/
theorem setIntegral_tangentialConvolve_mul [CompleteSpace E] (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S)
    (L : E →L[ℝ] ℝ) {u : Point n → E}
    (hu : ContinuousOn u (cylinder n S)) (huB : cylSup S u < ⊤)
    {w : Point n → ℝ} (hw : IntegrableOn w (cylinder n R)) :
    (∫ p in cylinder n R, L (tangentialConvolve ℓ K u p) * w p) =
      ∫ a in Metric.closedBall (0 : Vec n) ℓ,
        K a * ∫ p in cylinder n R, L (u (spineRescale a 1 p)) * w p := by
  let A := Metric.closedBall (0 : Vec n) ℓ
  let D := cylinder n R
  let μ : Measure (Vec n) := volume.restrict A
  let ν : Measure (Point n) := volume.restrict D
  let F (a : Vec n) (p : Point n) := K a * L (u (spineRescale a 1 p)) * w p
  have hD : MeasurableSet D := measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet
  have hF : Integrable (Function.uncurry F) (μ.prod ν) :=
    integrable_tangentialConvolve_pairing_product ℓ K hK hfit L hu huB hw
  calc
    _ = ∫ p in D, (∫ a in A, F a p) := by
      apply setIntegral_congr_fun hD
      intro p hp
      have hSlice : IntegrableOn (fun a => K a • u (spineRescale a 1 p)) A :=
        integrableOn_tangentialConvolve_integrand ℓ K hK hfit hu hp
      change L (∫ a in A, K a • u (spineRescale a 1 p)) * w p = ∫ a in A, F a p
      rw [← L.integral_comp_comm hSlice]
      simp only [F, map_smul, smul_eq_mul, integral_mul_const]
    _ = ∫ a in A, (∫ p in D, F a p) :=
      (integral_integral_swap (μ := μ) (ν := ν) (f := F) hF).symm
    _ = _ := by simp only [F, A, D, mul_assoc, integral_const_mul]

end Schauder.Analyticity
