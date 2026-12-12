import Schauder.Analyticity.ProjectedSystem.AreaVariation.HausdorffAreaLinear
import Mathlib.Analysis.InnerProductSpace.NormDet
import TauCeti.Analysis.Normed.Algebra.SquareRoot

/-! # The linear Jacobian of a Euclidean chart -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

/-- The square root of the Gram determinant of the images of the source
coordinate vectors, allowing different source and target dimensions. -/
def regularChartJacobian {N D : ℕ} (T : Vec N →L[ℝ] Vec D) : ℝ :=
  Real.sqrt (Matrix.gram ℝ (fun i : Fin N => T (EuclideanSpace.single i 1))).det

theorem continuous_regularChartJacobian {N D : ℕ} :
    Continuous (regularChartJacobian : (Vec N →L[ℝ] Vec D) → ℝ) := by
  unfold regularChartJacobian
  apply Real.continuous_sqrt.comp
  apply Continuous.matrix_det
  refine continuous_matrix fun i j => ?_
  simp only [Matrix.gram_apply]
  exact (ContinuousLinearMap.apply ℝ (Vec D) (EuclideanSpace.single i 1)).continuous.inner
    (ContinuousLinearMap.apply ℝ (Vec D) (EuclideanSpace.single j 1)).continuous

theorem regularChartJacobian_eq_normDet {N D : ℕ} (T : Vec N →L[ℝ] Vec D) :
    regularChartJacobian T = T.toLinearMap.normDet := by
  have h := T.toLinearMap.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin N) ℝ)
  have hgram :
      T.toLinearMap.normDet ^ 2 =
        (Matrix.gram ℝ (fun i : Fin N => T (EuclideanSpace.single i 1))).det := by
    simpa only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
      RCLike.ofReal_real_eq_id, id_eq] using h
  rw [regularChartJacobian, ← hgram, Real.sqrt_sq T.toLinearMap.normDet_nonneg]

theorem regularChartJacobian_pos {N D : ℕ} (T : Vec N →L[ℝ] Vec D)
    (hT : Function.Injective T) : 0 < regularChartJacobian T := by
  rw [regularChartJacobian_eq_normDet]
  refine lt_of_le_of_ne T.toLinearMap.normDet_nonneg ?_
  intro h
  exact (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h.symm) (LinearMap.ker_eq_bot.mpr hT)

private theorem analyticAt_realSqrt_one : AnalyticAt ℝ Real.sqrt 1 := by
  apply (TauCeti.analyticAt_sqrtNearOne (A := ℝ)).congr
  apply TauCeti.eventually_sqrtNearOne_eq_of_tendsto
  · simpa only [Real.sqrt_one] using (Real.continuous_sqrt.continuousAt (x := (1 : ℝ))).tendsto
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with x hx
    exact Real.mul_self_sqrt hx.le

private theorem analyticAt_realSqrt_of_pos {c : ℝ} (hc : 0 < c) :
    AnalyticAt ℝ Real.sqrt c := by
  have h : AnalyticAt ℝ (fun x : ℝ => x / c) c := analyticAt_id.div_const
  have hs : AnalyticAt ℝ (fun x => Real.sqrt (x / c)) c :=
    analyticAt_realSqrt_one.comp_of_eq h (div_self hc.ne')
  apply ((analyticAt_const (v := Real.sqrt c)).mul hs).congr
  filter_upwards with x
  change Real.sqrt c * Real.sqrt (x / c) = Real.sqrt x
  rw [← Real.sqrt_mul hc.le, mul_div_cancel₀ x hc.ne']

private theorem analyticAt_gram_det {N D : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Fin N → E → Vec D} {x : E} (hv : ∀ i, AnalyticAt ℝ (v i) x) :
    AnalyticAt ℝ (fun y => (Matrix.gram ℝ (fun i => v i y)).det) x := by
  simp only [Matrix.det_apply', Matrix.gram_apply]
  apply Finset.analyticAt_fun_sum
  intro σ _
  have hprod : AnalyticAt ℝ
      (fun y => ∏ i : Fin N, inner ℝ (v (σ i) y) (v i y)) x := by
    refine Finset.analyticAt_fun_prod Finset.univ fun i _ => ?_
    exact ((innerSL ℝ (E := Vec D)).analyticAt_bilinear (v (σ i) x, v i x)).comp₂
      (hv (σ i)) (hv i)
  exact analyticAt_const.fun_mul hprod

/-- The Gram density of a varying frame is analytic wherever its Gram
determinant is positive. -/
theorem analyticAt_sqrt_gram_det {N D : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Fin N → E → Vec D} {x : E} (hv : ∀ i, AnalyticAt ℝ (v i) x)
    (hx : 0 < (Matrix.gram ℝ (fun i => v i x)).det) :
    AnalyticAt ℝ (fun y => Real.sqrt (Matrix.gram ℝ (fun i => v i y)).det) x :=
  have hdet := analyticAt_gram_det hv
  AnalyticAt.comp (f := fun y => (Matrix.gram ℝ (fun i => v i y)).det)
    (analyticAt_realSqrt_of_pos hx) hdet

/-- A varying analytic frame with identity model Gram matrix has density one
at the model and real-analytic density there. -/
theorem analyticAt_sqrt_gram_det_of_gram_eq_one {N D : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Fin N → E → Vec D} {x : E} (hv : ∀ i, AnalyticAt ℝ (v i) x)
    (hx : Matrix.gram ℝ (fun i => v i x) = 1) :
    AnalyticAt ℝ (fun y => Real.sqrt (Matrix.gram ℝ (fun i => v i y)).det) x ∧
      Real.sqrt (Matrix.gram ℝ (fun i => v i x)).det = 1 := by
  exact ⟨analyticAt_sqrt_gram_det hv (by rw [hx, Matrix.det_one]; exact zero_lt_one),
    by rw [hx, Matrix.det_one, Real.sqrt_one]⟩

/-- The linear chart Jacobian is real-analytic at each injective derivative. -/
theorem analyticAt_regularChartJacobian {N D : ℕ} {T : Vec N →L[ℝ] Vec D}
    (hT : Function.Injective T) :
    AnalyticAt ℝ (regularChartJacobian : (Vec N →L[ℝ] Vec D) → ℝ) T := by
  apply analyticAt_sqrt_gram_det
  · intro i
    exact (ContinuousLinearMap.apply ℝ (Vec D) (EuclideanSpace.single i 1)).analyticAt T
  · exact Real.sqrt_pos.mp (regularChartJacobian_pos T hT)

/-- Orthonormally framed linear models have unit chart Jacobian. -/
theorem regularChartJacobian_linearIsometry {N D : ℕ} (T : Vec N →ₗᵢ[ℝ] Vec D) :
    regularChartJacobian T.toContinuousLinearMap = 1 := by
  rw [regularChartJacobian_eq_normDet]
  exact T.normDet_eq_one

/-- Linear images have normalized Hausdorff area given by the Gram Jacobian
times source volume. The formula applies to arbitrary subsets of the source. -/
theorem hausdorffArea_image_continuousLinearMap {N D : ℕ} (T : Vec N →L[ℝ] Vec D)
    (S : Set (Vec N)) :
    hausdorffArea N (T '' S) = ENNReal.ofReal (regularChartJacobian T) * volume S := by
  have hdim : Module.finrank ℝ (Vec N) = N := by simp [Vec]
  have h := T.toLinearMap.hausdorffMeasure_image S
  rw [hdim] at h
  change (μH[(N : ℝ)] : Measure (Vec D)) (T '' S) =
    ENNReal.ofReal T.toLinearMap.normDet * (μH[(N : ℝ)] : Measure (Vec N)) S at h
  rw [← hausdorffArea_self N, regularChartJacobian_eq_normDet]
  simp only [hausdorffArea, smul_apply, smul_eq_mul, h]
  exact mul_left_comm _ _ _

/-- The linear area formula as an equality of measures, restricted to the
image of an arbitrary source subset. -/
theorem smul_map_volume_restrict_eq_hausdorffArea_restrict_image {N D : ℕ}
    (T : Vec N →L[ℝ] Vec D) (S : Set (Vec N)) :
    ENNReal.ofReal (regularChartJacobian T) • ((volume : Measure (Vec N)).restrict S).map T =
      (hausdorffArea N).restrict (T '' S) := by
  ext U hU
  rw [smul_apply, smul_eq_mul, Measure.map_apply T.continuous.measurable hU,
    Measure.restrict_apply (T.continuous.measurable hU), Measure.restrict_apply hU,
    ← hausdorffArea_image_continuousLinearMap]
  congr 1
  ext x
  constructor
  · rintro ⟨z, ⟨hzU, hzS⟩, rfl⟩
    exact ⟨hzU, ⟨z, hzS, rfl⟩⟩
  · rintro ⟨hxU, z, hzS, rfl⟩
    exact ⟨z, ⟨hxU, hzS⟩, rfl⟩

/-- The linear area formula on the entire image plane. -/
theorem smul_map_volume_eq_hausdorffArea_restrict_range {N D : ℕ}
    (T : Vec N →L[ℝ] Vec D) :
    ENNReal.ofReal (regularChartJacobian T) • (volume : Measure (Vec N)).map T =
      (hausdorffArea N).restrict (range T) := by
  simpa only [Measure.restrict_univ, image_univ] using
    smul_map_volume_restrict_eq_hausdorffArea_restrict_image T univ

end

end Schauder.Analyticity
