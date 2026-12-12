import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationaryTiltFromHeightCutoff

/-! # The unweighted tilt estimate on concentric balls -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff Polynomial

variable {D : ℕ}

private theorem hasDerivAt_expNegInvGlue (t : ℝ) :
    HasDerivAt expNegInvGlue (t⁻¹ ^ 2 * expNegInvGlue t) t := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : ℝ[X]) t

private theorem expNegInvGlue_derivative_le (t : ℝ) :
    t⁻¹ ^ 2 * expNegInvGlue t ≤ 4 * Real.exp (-2) := by
  by_cases ht : 0 < t
  · let u := t⁻¹
    have hu : 0 ≤ u := inv_nonneg.mpr ht.le
    have h := pow_le_pow_left₀ (mul_nonneg (by positivity : 0 ≤ u / 2)
      (Real.exp_pos (-(u / 2))).le) (Real.mul_exp_neg_le_exp_neg_one (u / 2)) 2
    have h₁ : Real.exp (-(u / 2)) ^ 2 = Real.exp (-u) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have h₂ : Real.exp (-1) ^ 2 = Real.exp (-2) := by
      rw [pow_two, ← Real.exp_add]
      norm_num
    rw [mul_pow, h₁, h₂] at h
    change u ^ 2 * expNegInvGlue t ≤ _
    rw [expNegInvGlue, ite_eq_right ht.not_ge]
    change u ^ 2 * Real.exp (-u) ≤ _
    calc
      _ = 4 * ((u / 2) ^ 2 * Real.exp (-u)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)
  · rw [expNegInvGlue.zero_of_nonpos (le_of_not_gt ht), mul_zero]
    positivity

private theorem norm_deriv_smoothTransition_le_four (t : ℝ) :
    ‖deriv Real.smoothTransition t‖ ≤ 4 := by
  let a := expNegInvGlue t
  let b := expNegInvGlue (1 - t)
  let da := t⁻¹ ^ 2 * a
  let db := (1 - t)⁻¹ ^ 2 * b
  have ha : 0 ≤ a := expNegInvGlue.nonneg _
  have hb : 0 ≤ b := expNegInvGlue.nonneg _
  have hda : 0 ≤ da := mul_nonneg (sq_nonneg _) ha
  have hdb : 0 ≤ db := mul_nonneg (sq_nonneg _) hb
  have hDen : 0 < a + b := Real.smoothTransition.pos_denom t
  have hhalf : expNegInvGlue ((1 : ℝ) / 2) = Real.exp (-2) := by norm_num [expNegInvGlue]
  have hDenMin : Real.exp (-2) ≤ a + b := by
    rw [← hhalf]
    by_cases h : (1 / 2 : ℝ) ≤ t
    · exact (expNegInvGlue.monotone h).trans (le_add_of_nonneg_right hb)
    · have h' : (1 / 2 : ℝ) ≤ 1 - t := by linarith only [h]
      exact (expNegInvGlue.monotone h').trans (le_add_of_nonneg_left ha)
  have hB : HasDerivAt (fun z : ℝ => expNegInvGlue (1 - z)) (-db) t := by
    have harg : HasDerivAt (fun z : ℝ => 1 - z) (-1) t := by
      simpa only [id_eq] using (hasDerivAt_id t).const_sub 1
    simpa only [db, b, Function.comp_def, mul_neg_one] using
      (hasDerivAt_expNegInvGlue (1 - t)).comp t harg
  have hA : HasDerivAt expNegInvGlue da t := hasDerivAt_expNegInvGlue t
  have hFormula : deriv Real.smoothTransition t = (da * b + a * db) / (a + b) ^ 2 := by
    have h := (hA.div (hA.add hB) hDen.ne').deriv
    change deriv Real.smoothTransition t = _ at h
    rw [h]
    change (da * (a + b) - a * (da + -db)) / (a + b) ^ 2 = _
    congr 1
    ring
  rw [hFormula, Real.norm_of_nonneg (div_nonneg (by positivity) (sq_nonneg _))]
  apply (div_le_iff₀ (sq_pos_of_pos hDen)).2
  calc
    _ ≤ (4 * Real.exp (-2)) * b + a * (4 * Real.exp (-2)) :=
      add_le_add (mul_le_mul_of_nonneg_right (expNegInvGlue_derivative_le t) hb)
        (mul_le_mul_of_nonneg_left (expNegInvGlue_derivative_le (1 - t)) ha)
    _ = (4 * Real.exp (-2)) * (a + b) := by ring
    _ ≤ (4 * (a + b)) * (a + b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDenMin (by norm_num)) hDen.le
    _ = _ := by ring

private theorem exists_ball_tiltCutoff (c : Vec D) {r : ℝ} (hr : 0 < r) :
    ∃ ψ : Vec D → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ ball c (2 * r) ∧ (∀ x ∈ ball c r, ψ x = 1) ∧
      ∀ x, ‖fderiv ℝ ψ x‖ ≤ 16 / r := by
  let s : ℝ := (r ^ 2)⁻¹
  let f (x : Vec D) := 2 - s * ‖x - c‖ ^ 2
  let ψ := Real.smoothTransition ∘ f
  have hs : 0 ≤ s := inv_nonneg.mpr (sq_nonneg r)
  have hfc : ContDiff ℝ 1 f :=
    contDiff_const.sub (contDiff_const.mul
      ((contDiff_id.sub (contDiff_const (c := c))).norm_sq (𝕜 := ℝ)))
  have hψc : ContDiff ℝ 1 ψ := Real.smoothTransition.contDiff.comp hfc
  have hSupp : tsupport ψ ⊆ closedBall c (3 * r / 2) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hn
    have hLarge : 3 * r / 2 < ‖x - c‖ := by simpa only [mem_closedBall, dist_eq_norm, not_le] using hn
    have hSq : (3 * r / 2) ^ 2 < ‖x - c‖ ^ 2 :=
      (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mpr hLarge
    have hArg : f x ≤ 0 := by
      change 2 - s * ‖x - c‖ ^ 2 ≤ 0
      apply sub_nonpos.mpr
      rw [show s * ‖x - c‖ ^ 2 = ‖x - c‖ ^ 2 / r ^ 2 by simp only [s, div_eq_mul_inv, mul_comm]]
      exact (le_div_iff₀ (sq_pos_of_pos hr)).2 (by nlinarith only [hSq, sq_nonneg r])
    exact hx (Real.smoothTransition.zero_of_nonpos hArg)
  have hCompact : HasCompactSupport ψ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hSupp
  have hOuter : tsupport ψ ⊆ ball c (2 * r) :=
    hSupp.trans (closedBall_subset_ball (by linarith))
  refine ⟨ψ, hψc, hCompact, hOuter, ?_, ?_⟩
  · intro x hx
    apply Real.smoothTransition.one_of_one_le
    have hSmall : ‖x - c‖ < r := by simpa only [mem_ball, dist_eq_norm] using hx
    have hSq := (sq_lt_sq₀ (norm_nonneg _) hr.le).mpr hSmall
    change 1 ≤ 2 - s * ‖x - c‖ ^ 2
    rw [show s * ‖x - c‖ ^ 2 = ‖x - c‖ ^ 2 / r ^ 2 by simp only [s, div_eq_mul_inv, mul_comm]]
    have hOne : ‖x - c‖ ^ 2 / r ^ 2 ≤ 1 :=
      (div_le_iff₀ (sq_pos_of_pos hr)).2 (by simpa only [one_mul] using hSq.le)
    linarith only [hOne]
  · intro x
    by_cases hx : x ∈ ball c (2 * r)
    · have hxnorm : ‖x - c‖ ≤ 2 * r := by
        simpa only [dist_eq_norm] using (mem_ball.mp hx).le
      have hF : HasFDerivAt f (-(s • ((2 : ℝ) • innerSL ℝ (x - c)))) x := by
        have hN := ((hasFDerivAt_id x).sub_const c).norm_sq
        have hTwo : (2 : ℝ) • innerSL ℝ (x - c) = (2 : ℕ) • innerSL ℝ (x - c) := by
          simpa only [Nat.cast_ofNat] using (Nat.cast_smul_eq_nsmul ℝ 2 (innerSL ℝ (x - c)))
        rw [hTwo]
        simpa only [f, Pi.smul_apply, smul_eq_mul, id_eq, ContinuousLinearMap.comp_id] using
          ((hN.const_smul s).const_sub 2)
      have hSmooth : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
      have hD := ((hSmooth.differentiable (by norm_num) (f x)).hasDerivAt.comp_hasFDerivAt x hF).fderiv
      change ‖fderiv ℝ (Real.smoothTransition ∘ f) x‖ ≤ _
      rw [hD, norm_smul, norm_neg, norm_smul, norm_smul, innerSL_apply_norm,
        Real.norm_of_nonneg hs, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ ≤ 4 * (s * (2 * ‖x - c‖)) :=
          mul_le_mul_of_nonneg_right (norm_deriv_smoothTransition_le_four _) (by positivity)
        _ ≤ 4 * (s * (2 * (2 * r))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hxnorm (by norm_num)) hs) (by norm_num)
        _ = _ := by
          dsimp only [s]
          field_simp [hr.ne']
          norm_num
    · have hnot : x ∉ tsupport ψ := fun h => hx (hOuter h)
      rw [fderiv_of_notMem_tsupport ℝ hnot, norm_zero]
      positivity

/-- The integrated fixed-plane tilt on `B(c,r)` is bounded by the planar
height on `B(c,2r)` with a numerical constant independent of dimension. -/
theorem IsMultiplicityOneStationary.integral_ballTilt_le_integral_doubleBallHeight
    {N : ℕ} {M : VarifoldMeasure D} (hM : IsMultiplicityOneStationary N M)
    (c : Vec D) (Q : Submodule ℝ (Vec D)) {r : ℝ} (hr : 0 < r) :
    let μ := weight M
    let T (x : Vec D) := LinearMap.trace ℝ (Vec D)
      (Q.starProjection.comp (tangentProjection μ.support x)).toLinearMap
    let H (x : Vec D) := ‖Q.starProjection (x - c)‖ ^ 2
    IntegrableOn T (ball c r) μ ∧ IntegrableOn H (ball c (2 * r)) μ ∧
      (∫ x in ball c r, T x ∂μ) ≤ (1024 / r ^ 2) * (∫ x in ball c (2 * r), H x ∂μ) := by
  intro μ T H
  let _ : IsLocallyFiniteMeasure μ := hM.1
  obtain ⟨ψ, hψ, hψc, hSupp, hOne, hGrad⟩ := exists_ball_tiltCutoff c hr
  let A (x : Vec D) := ψ x ^ 2 * T x
  let B (x : Vec D) := ‖fderiv ℝ ψ x‖ ^ 2 * H x
  obtain ⟨hAi, hBi, hAB⟩ : Integrable A μ ∧ Integrable B μ ∧
      (∫ x, A x ∂μ) ≤ 4 * (∫ x, B x ∂μ) :=
    hM.integral_cutoffTilt_le_four_integral_cutoffHeight c Q hψ hψc
  have hT (x : Vec D) : 0 ≤ T x := by
    let P := Submodule.span ℝ (tangentConeAt ℝ μ.support x)
    change 0 ≤ LinearMap.trace ℝ (Vec D) (Q.starProjection.comp P.starProjection).toLinearMap
    rw [trace_starProjection_comp_starProjection_eq_sum_sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEq : EqOn A T (ball c r) := by
    intro x hx
    simp only [A, hOne x hx, one_pow, one_mul]
  have hTi : IntegrableOn T (ball c r) μ := hAi.integrableOn.congr_fun hEq measurableSet_ball
  have hLeft : (∫ x in ball c r, T x ∂μ) ≤ ∫ x, A x ∂μ := by
    rw [← setIntegral_congr_fun measurableSet_ball hEq]
    exact setIntegral_le_integral hAi
      (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (hT x))
  have hHc : Continuous H :=
    (Q.starProjection.continuous.comp (continuous_id.sub continuous_const)).norm.pow 2
  have hHi : IntegrableOn H (ball c (2 * r)) μ :=
    (hHc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hRight : (∫ x, B x ∂μ) ≤ (16 / r) ^ 2 * (∫ x in ball c (2 * r), H x ∂μ) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball c (2 * r))
      (f := B) (fun x hx => by
        have hnot : x ∉ tsupport ψ := fun h => hx (hSupp h)
        simp only [B, fderiv_of_notMem_tsupport ℝ hnot, norm_zero, zero_pow
          (by decide : (2 : ℕ) ≠ 0), zero_mul])]
    rw [← integral_const_mul]
    apply integral_mono hBi.integrableOn (hHi.const_mul _)
    intro x
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hGrad x) 2)
      (sq_nonneg _)
  refine ⟨hTi, hHi, ?_⟩
  calc
    _ ≤ 4 * (∫ x, B x ∂μ) := hLeft.trans hAB
    _ ≤ 4 * ((16 / r) ^ 2 * (∫ x in ball c (2 * r), H x ∂μ)) :=
      mul_le_mul_of_nonneg_left hRight (by norm_num)
    _ = _ := by rw [div_pow]; ring

end Schauder.Analyticity
