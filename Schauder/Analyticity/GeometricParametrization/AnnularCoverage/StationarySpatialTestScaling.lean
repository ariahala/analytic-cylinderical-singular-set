import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationaryPlaneCutoff
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationaryRadialCutoff
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Scaling a compact spatial test of a stationary varifold -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {D N : ℕ} {M : VarifoldMeasure D}

private noncomputable def spatialTestArgument (c : Vec D) (ρ : ℝ) (x : Vec D) : Vec D :=
  ρ⁻¹ • (x - c)

private theorem continuous_spatialTestArgument (c : Vec D) (ρ : ℝ) :
    Continuous (spatialTestArgument c ρ) := by
  change Continuous (fun x : Vec D => ρ⁻¹ • (x - c))
  have hDifference : Continuous (fun x : Vec D => x - c) := continuous_id.sub continuous_const
  exact (continuous_const : Continuous (fun _ : Vec D => ρ⁻¹)).smul hDifference

private theorem exists_pos_ball_spatialTest_zero {φ : Vec D → ℝ} (hφ : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R < ‖x‖ → φ x = 0 ∧ fderiv ℝ φ x = 0 := by
  obtain ⟨R, hR, hSub⟩ := hφ.isBounded.subset_closedBall_lt 0 (0 : Vec D)
  refine ⟨R, hR, fun x hx => ?_⟩
  have hn : x ∉ tsupport φ := fun h => hx.not_ge (by simpa only [mem_closedBall, dist_zero_right] using hSub h)
  exact ⟨Function.notMem_support.mp (fun h => hn (subset_tsupport φ h)), fderiv_of_notMem_tsupport ℝ hn⟩

private theorem hasCompactSupport_spatialTest_scaled (c : Vec D) {ρ : ℝ} (hρ : 0 < ρ)
    {φ : Vec D → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun x => φ (spatialTestArgument c ρ x)) := by
  obtain ⟨R, hR, hzero⟩ := exists_pos_ball_spatialTest_zero hφ
  refine (isCompact_closedBall c (ρ * R)).of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_minimal ?_ isClosed_closedBall
  intro x hx
  by_contra hb
  have hDist : ρ * R < ‖x - c‖ := by simpa only [mem_closedBall, dist_eq_norm, not_le] using hb
  have hNorm : R < ‖spatialTestArgument c ρ x‖ := by
    rw [spatialTestArgument, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), ← div_eq_inv_mul]
    exact (lt_div_iff₀ hρ).2 (by simpa only [mul_comm] using hDist)
  exact hx (hzero _ hNorm).1

private theorem fderiv_spatialTest_scaled (c : Vec D) (ρ : ℝ) {φ : Vec D → ℝ}
    (hφ : ContDiff ℝ 1 φ) (x v : Vec D) :
    fderiv ℝ (fun y => φ (spatialTestArgument c ρ y)) x v =
      fderiv ℝ φ (spatialTestArgument c ρ x) (ρ⁻¹ • v) := by
  have hA : HasFDerivAt (spatialTestArgument c ρ)
      (ρ⁻¹ • ContinuousLinearMap.id ℝ (Vec D)) x := by
    have hId : HasFDerivAt (fun y : Vec D => y - c) (ContinuousLinearMap.id ℝ (Vec D)) x :=
      (hasFDerivAt_id x).sub_const c
    exact hId.const_smul (ρ⁻¹)
  have hScale : HasFDerivAt (fun y => φ (spatialTestArgument c ρ y))
      ((fderiv ℝ φ (spatialTestArgument c ρ x)).comp
        (ρ⁻¹ • ContinuousLinearMap.id ℝ (Vec D))) x :=
    ((hφ.differentiable (by simp) _).hasFDerivAt).comp x hA
  rw [hScale.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply]

/-- The stationary trace identity for a compact spatial test at scale `ρ`. -/
theorem Stationary.scaled_spatial_test_firstVariation (hM : Stationary M)
    (c : Vec D) {ρ : ℝ} (hρ : 0 < ρ) {φ : Vec D → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hCompact : HasCompactSupport φ) :
    let F (z : Vec D × PlaneMatrix D) :=
      let x := ρ⁻¹ • (z.1 - c)
      φ x * LinearMap.trace ℝ (Vec D) z.2.toLinearMap + fderiv ℝ φ x (z.2 x)
    Integrable F M ∧ (∫ z, F z ∂M) = 0 := by
  intro F
  let ψ (x : Vec D) := φ (spatialTestArgument c ρ x)
  have hA : ContDiff ℝ 1 (spatialTestArgument c ρ) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have h := hM.fixedLinear_cutoff_firstVariation c (ContinuousLinearMap.id ℝ (Vec D))
    (hφ.comp hA) (hasCompactSupport_spatialTest_scaled c hρ hCompact)
  have hEq : (fun z : Vec D × PlaneMatrix D =>
      ψ z.1 * LinearMap.trace ℝ (Vec D) ((ContinuousLinearMap.id ℝ (Vec D)).comp z.2).toLinearMap +
        fderiv ℝ ψ z.1 (z.2 ((ContinuousLinearMap.id ℝ (Vec D)) (z.1 - c)))) = F := by
    funext z
    simp only [ContinuousLinearMap.id_comp, ContinuousLinearMap.id_apply]
    have hD := fderiv_spatialTest_scaled c ρ hφ z.1 (z.2 (z.1 - c))
    change fderiv ℝ ψ z.1 (z.2 (z.1 - c)) = _ at hD
    rw [hD]
    simp only [ψ, F, spatialTestArgument, map_smul]
  rw [← hEq]
  exact h

/-- In the spatial marginal, the trace in the scaled test is the dimension
of the regular tangent plane. -/
theorem IsMultiplicityOneStationary.scaled_spatial_test_firstVariation_weight
    (hM : IsMultiplicityOneStationary N M) (c : Vec D) {ρ : ℝ} (hρ : 0 < ρ)
    {φ : Vec D → ℝ} (hφ : ContDiff ℝ 1 φ) (hCompact : HasCompactSupport φ) :
    let F (x : Vec D) :=
      let z := ρ⁻¹ • (x - c)
      (N : ℝ) * φ z + fderiv ℝ φ z (tangentProjection (weight M).support x z)
    Integrable F (weight M) ∧ (∫ x, F x ∂(weight M)) = 0 := by
  intro F
  let S := (weight M).support
  let ψ (x : Vec D) := φ (spatialTestArgument c ρ x)
  have hA : ContDiff ℝ 1 (spatialTestArgument c ρ) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have h := hM.fixedLinear_cutoff_firstVariation_weight c (ContinuousLinearMap.id ℝ (Vec D))
    (hφ.comp hA) (hasCompactSupport_spatialTest_scaled c hρ hCompact)
  let G (x : Vec D) := ψ x * LinearMap.trace ℝ (Vec D)
    ((ContinuousLinearMap.id ℝ (Vec D)).comp (tangentProjection S x)).toLinearMap +
    fderiv ℝ ψ x (tangentProjection S x ((ContinuousLinearMap.id ℝ (Vec D)) (x - c)))
  change Integrable G (weight M) ∧ (∫ x, G x ∂(weight M)) = 0 at h
  have hEq : G =ᵐ[weight M] F := by
    rw [hM.weight_eq_regularArea]
    filter_upwards [ae_restrict_mem (μ := hausdorffArea N)
      (measurableSet_regularSet N (weight M).isClosed_support.measurableSet)] with x hx
    have hTrace : LinearMap.trace ℝ (Vec D) (tangentProjection S x).toLinearMap = (N : ℝ) :=
      tangentProjection_trace_eq_of_mem_regularSet hx
    have hD := fderiv_spatialTest_scaled c ρ hφ x (tangentProjection S x (x-c))
    change fderiv ℝ ψ x (tangentProjection S x (x-c)) = _ at hD
    simp only [G, ContinuousLinearMap.id_comp, ContinuousLinearMap.id_apply]
    rw [hTrace, hD]
    simp only [ψ, F, spatialTestArgument, map_smul, S]
    rw [mul_comm (φ (ρ⁻¹ • (x - c))) (N : ℝ)]
  exact ⟨h.1.congr hEq, (integral_congr_ae hEq.symm).trans h.2⟩

/-- The normalized compact spatial test integral at a physical scale. -/
noncomputable def scaledSpatialTestMass (N : ℕ) (μ : Measure (Vec D))
    (c : Vec D) (φ : Vec D → ℝ) (ρ : ℝ) : ℝ :=
  ∫ x, ρ ^ (-(N : ℤ)) * φ (spatialTestArgument c ρ x) ∂μ

private noncomputable def scaledSpatialTestDerivative (N : ℕ) (c : Vec D)
    (φ : Vec D → ℝ) (ρ : ℝ) (x : Vec D) : ℝ :=
  let z := spatialTestArgument c ρ x
  (-(ρ ^ (-(N : ℤ) - 1))) * ((N : ℝ) * φ z + fderiv ℝ φ z z)

private theorem hasDerivAt_spatialTestArgument (c x : Vec D) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r => spatialTestArgument c r x) (-ρ⁻¹ • spatialTestArgument c ρ x) ρ := by
  have hEq : -ρ⁻¹ • spatialTestArgument c ρ x = (-(ρ ^ 2)⁻¹) • (x - c) := by
    change -ρ⁻¹ • (ρ⁻¹ • (x - c)) = _
    rw [smul_smul, pow_two, mul_inv, neg_mul]
  rw [hEq]
  exact (hasDerivAt_inv hρ.ne').smul_const (x - c)

private theorem hasDerivAt_scaledSpatialTestIntegrand (N : ℕ) (c x : Vec D)
    {φ : Vec D → ℝ} (hφ : ContDiff ℝ 1 φ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r => r ^ (-(N : ℤ)) * φ (spatialTestArgument c r x))
      (scaledSpatialTestDerivative N c φ ρ x) ρ := by
  let z := spatialTestArgument c ρ x
  have hTest : HasDerivAt (fun r => φ (spatialTestArgument c r x))
      (fderiv ℝ φ z (-ρ⁻¹ • z)) ρ :=
    ((hφ.differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt ρ
      (hasDerivAt_spatialTestArgument c x hρ)
  have h := (hasDerivAt_zpow (-(N : ℤ)) ρ (Or.inl hρ.ne')).mul hTest
  have hPower : ρ ^ (-(N : ℤ)) = ρ ^ (-(N : ℤ) - 1) * ρ := by
    rw [← zpow_add_one₀ hρ.ne', sub_add_cancel]
  convert h using 1
  simp only [scaledSpatialTestDerivative, z, map_smul,
    smul_eq_mul, Int.cast_neg, Int.cast_natCast]
  rw [hPower]
  field_simp [hρ.ne']
  ring

private theorem outside_spatialTest_radius {c x : Vec D} {ρ R B : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R) (hρB : ρ ≤ B) (hx : x ∉ closedBall c (B * R)) :
    R < ‖spatialTestArgument c ρ x‖ := by
  have hDist : B * R < ‖x - c‖ := by simpa only [mem_closedBall, dist_eq_norm, not_le] using hx
  rw [spatialTestArgument, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), ← div_eq_inv_mul]
  exact (lt_div_iff₀ hρ).2 (by
    rw [mul_comm R ρ]
    exact (mul_le_mul_of_nonneg_right hρB hR.le).trans_lt hDist)

/-- The parameter derivative of a compact spatial test for any locally finite measure. -/
theorem hasDerivAt_scaledSpatialTestMass (N : ℕ) (μ : Measure (Vec D))
    [IsLocallyFiniteMeasure μ] (c : Vec D) {φ : Vec D → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hCompact : HasCompactSupport φ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (scaledSpatialTestMass N μ c φ)
      (∫ x, scaledSpatialTestDerivative N c φ ρ x ∂μ) ρ := by
  obtain ⟨R, hR, hZero⟩ := exists_pos_ball_spatialTest_zero hCompact
  let K := closedBall c ((2 * ρ) * R)
  let S := Ioo (ρ / 2) (2 * ρ)
  let W := Icc (ρ / 2) (2 * ρ) ×ˢ K
  let F (r : ℝ) (x : Vec D) := r ^ (-(N : ℤ)) * φ (spatialTestArgument c r x)
  let F' := scaledSpatialTestDerivative N c φ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hW : IsCompact W := isCompact_Icc.prod hK
  have hS : S ∈ 𝓝 ρ := Ioo_mem_nhds (by linarith only [hρ]) (by linarith only [hρ])
  have hρS : ρ ∈ S := mem_of_mem_nhds hS
  have hPos (z : ℝ × Vec D) (hz : z ∈ W) : 0 < z.1 := (half_pos hρ).trans_le hz.1.1
  have hA (r : ℝ) : Continuous (spatialTestArgument c r) := continuous_spatialTestArgument c r
  have hAW : ContinuousOn (fun z : ℝ × Vec D => spatialTestArgument c z.1 z.2) W :=
    (continuous_fst.continuousOn.inv₀ (fun z hz => (hPos z hz).ne')).smul
      (continuous_snd.sub continuous_const).continuousOn
  have hDφ := hφ.continuous_fderiv (by simp)
  have hF (r : ℝ) : Continuous (F r) := continuous_const.mul (hφ.continuous.comp (hA r))
  have hF' (r : ℝ) : Continuous (F' r) :=
    continuous_const.mul ((continuous_const.mul (hφ.continuous.comp (hA r))).add
      ((hDφ.comp (hA r)).clm_apply (hA r)))
  have hF'W : ContinuousOn (fun z : ℝ × Vec D => F' z.1 z.2) W :=
    ((continuous_fst.continuousOn.zpow₀ _ (fun z hz => Or.inl (hPos z hz).ne')).neg).mul
      ((continuousOn_const.mul (hφ.continuous.comp_continuousOn hAW)).add
        ((hDφ.comp_continuousOn hAW).clm_apply hAW))
  obtain ⟨B,hB⟩ := hW.exists_bound_of_continuousOn hF'W
  have : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hBound : ∀ᵐ x ∂(μ.restrict K), ∀ r ∈ S, ‖F' r x‖ ≤ B := by
    filter_upwards [ae_restrict_mem (μ := μ) (isClosed_closedBall.measurableSet : MeasurableSet K)] with x hx r hr
    exact hB (r, x) ⟨Ioo_subset_Icc_self hr, hx⟩
  obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict K)
    (F := F) (F' := F') hS (Eventually.of_forall fun r => (hF r).aestronglyMeasurable)
    ((hF ρ).continuousOn.integrableOn_compact hK) (hF' ρ).aestronglyMeasurable
    hBound (integrable_const B) (Eventually.of_forall fun x r hr =>
      hasDerivAt_scaledSpatialTestIntegrand N c x hφ ((half_pos hρ).trans hr.1))
  have hEq : scaledSpatialTestMass N μ c φ =ᶠ[𝓝 ρ] fun r => ∫ x in K, F r x ∂μ := by
    filter_upwards [hS] with r hr
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (μ := μ) (f := F r) ?_).symm
    intro x hx
    have ht := outside_spatialTest_radius ((half_pos hρ).trans hr.1) hR hr.2.le hx
    simp only [F, (hZero _ ht).1, mul_zero]
  have hEq' : (∫ x in K, F' ρ x ∂μ) = ∫ x, F' ρ x ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have ht := outside_spatialTest_radius hρ hR hρS.2.le hx
    simp only [F', scaledSpatialTestDerivative, (hZero _ ht).1, (hZero _ ht).2,
      zero_apply, add_zero, mul_zero]
  exact hEq' ▸ hd.congr_of_eventuallyEq hEq

/-- Stationarity cancels the dimension and tangential derivative terms, leaving
the derivative of the normalized spatial test integral as its perpendicular
scaling term. -/
theorem IsMultiplicityOneStationary.hasDerivAt_scaledSpatialTestMass
    (hM : IsMultiplicityOneStationary N M) (c : Vec D) {φ : Vec D → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hCompact : HasCompactSupport φ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (scaledSpatialTestMass N (weight M) c φ)
      (-(ρ ^ (-(N : ℤ) - 1)) * ∫ x, (fderiv ℝ φ (ρ⁻¹ • (x-c)))
        (ρ⁻¹ • (x-c) - tangentProjection (weight M).support x (ρ⁻¹ • (x-c))) ∂(weight M)) ρ := by
  let _ : IsLocallyFiniteMeasure (weight M) := hM.1
  let z (x : Vec D) := spatialTestArgument c ρ x
  let G (x : Vec D) := (N : ℝ) * φ (z x) + (fderiv ℝ φ (z x)) (z x)
  let T (x : Vec D) := (N : ℝ) * φ (z x) +
    (fderiv ℝ φ (z x)) (tangentProjection (weight M).support x (z x))
  have hT : Integrable T (weight M) ∧ (∫ x, T x ∂(weight M)) = 0 :=
    hM.scaled_spatial_test_firstVariation_weight c hρ hφ hCompact
  obtain ⟨R, hR, hZero⟩ := exists_pos_ball_spatialTest_zero hCompact
  have hz : Continuous z := continuous_spatialTestArgument c ρ
  have hG : Continuous G := (continuous_const.mul (hφ.continuous.comp hz)).add
    (((hφ.continuous_fderiv (by simp)).comp hz).clm_apply hz)
  have hGcompact : HasCompactSupport G := by
    refine (isCompact_closedBall c (ρ * R)).of_isClosed_subset (isClosed_tsupport _) ?_
    apply closure_minimal ?_ isClosed_closedBall
    intro x hx
    by_contra hb
    have h := outside_spatialTest_radius hρ hR le_rfl hb
    exact hx (by simp only [G, z, (hZero _ h).1, (hZero _ h).2, mul_zero,
      zero_apply, add_zero])
  have hGint := hG.integrable_of_hasCompactSupport hGcompact (μ := weight M)
  have hDiff (x : Vec D) : G x - T x = fderiv ℝ φ (z x)
      (z x - tangentProjection (weight M).support x (z x)) := by
    rw [map_sub]
    simp only [G, T]
    ring
  have hs := Schauder.Analyticity.hasDerivAt_scaledSpatialTestMass N (weight M) c hφ hCompact hρ
  convert hs using 1
  change -(ρ ^ (-(N : ℤ) - 1)) * (∫ x, (fderiv ℝ φ (z x))
      (z x - tangentProjection (weight M).support x (z x)) ∂(weight M)) =
    (∫ x, -(ρ ^ (-(N : ℤ) - 1)) * G x ∂(weight M))
  rw [integral_const_mul]
  congr 1
  simp_rw [← hDiff]
  rw [integral_sub hGint hT.1, hT.2, sub_zero]

/-- The normalized spatial test integral is the integral against the spatial
weight of the prescribed blow-up. -/
theorem scaledSpatialTestMass_eq_integral_weight_blowup (N : ℕ) (M : VarifoldMeasure D)
    (c : Vec D) {φ : Vec D → ℝ} (hφ : Continuous φ) {ρ : ℝ} (hρ : 0 < ρ) :
    scaledSpatialTestMass N (weight M) c φ ρ = ∫ x, φ x ∂(weight (blowup N M c ρ)) := by
  let F (z : Vec D × PlaneMatrix D) := (spatialTestArgument c ρ z.1, z.2)
  have hA := (continuous_spatialTestArgument c ρ).measurable
  have hF : Measurable F := (hA.comp measurable_fst).prodMk measurable_snd
  have hMap : weight (blowup N M c ρ) =
      (ENNReal.ofReal ρ ^ N)⁻¹ • (weight M).map (spatialTestArgument c ρ) := by
    change (((ENNReal.ofReal ρ ^ N)⁻¹ • M.map F).map Prod.fst) =
      (ENNReal.ofReal ρ ^ N)⁻¹ • (M.map Prod.fst).map (spatialTestArgument c ρ)
    rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_map measurable_fst hF,
      Measure.map_map hA measurable_fst]
    rfl
  rw [hMap, integral_smul_measure, integral_map hA.aemeasurable hφ.aestronglyMeasurable]
  rw [scaledSpatialTestMass, integral_const_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hρ.le, zpow_neg, zpow_natCast, smul_eq_mul]

/-- The spatial test integral of the actual blow-up has the perpendicular
scaling derivative at every positive scale. -/
theorem IsMultiplicityOneStationary.hasDerivAt_integral_weight_blowup_spatialTest
    (hM : IsMultiplicityOneStationary N M) (c : Vec D) {φ : Vec D → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hCompact : HasCompactSupport φ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r => ∫ x, φ x ∂(weight (blowup N M c r)))
      (-(ρ ^ (-(N : ℤ) - 1)) * ∫ x, fderiv ℝ φ (ρ⁻¹ • (x-c))
        (ρ⁻¹ • (x-c) - tangentProjection (weight M).support x (ρ⁻¹ • (x-c))) ∂(weight M)) ρ := by
  apply (hM.hasDerivAt_scaledSpatialTestMass c hφ hCompact hρ).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hρ] with r hr
  exact (scaledSpatialTestMass_eq_integral_weight_blowup N M c hφ.continuous hr).symm

end Schauder.Analyticity
