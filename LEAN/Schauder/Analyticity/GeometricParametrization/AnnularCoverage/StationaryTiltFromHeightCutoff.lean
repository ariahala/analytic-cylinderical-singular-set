import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationaryPlaneCutoff

/-! # The cutoff tilt estimate for a stationary varifold -/

namespace Schauder.Analyticity

open Filter MeasureTheory
open scoped BigOperators

variable {D : ℕ}

private theorem trace_projection_comp_nonneg (Q P : Submodule ℝ (Vec D)) :
    0 ≤ LinearMap.trace ℝ (Vec D) (Q.starProjection.comp P.starProjection).toLinearMap := by
  rw [trace_starProjection_comp_starProjection_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem trace_projection_comp_le_dim (Q P : Submodule ℝ (Vec D)) :
    LinearMap.trace ℝ (Vec D) (Q.starProjection.comp P.starProjection).toLinearMap ≤ (D : ℝ) := by
  let e := EuclideanSpace.basisFun (Fin D) ℝ
  rw [trace_starProjection_comp_starProjection_eq_sum_sq]
  calc
    _ ≤ ∑ _i : Fin D, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have h := (Q.norm_starProjection_apply_le (P.starProjection (e i))).trans
        ((P.norm_starProjection_apply_le (e i)).trans_eq (e.norm_eq_one i))
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (one_pow 2)
    _ = _ := by simp

private theorem fixedPlane_cutoff_young (Q P : Submodule ℝ (Vec D)) (v : Vec D)
    (s : ℝ) (L : Vec D →L[ℝ] ℝ) :
    (1 / 2 : ℝ) * (s ^ 2 *
        LinearMap.trace ℝ (Vec D) (Q.starProjection.comp P.starProjection).toLinearMap) -
        2 * (‖L‖ ^ 2 * ‖Q.starProjection v‖ ^ 2) ≤
      s ^ 2 * LinearMap.trace ℝ (Vec D) (Q.starProjection.comp P.starProjection).toLinearMap +
        (2 * s) * L (P.starProjection (Q.starProjection v)) := by
  let t := LinearMap.trace ℝ (Vec D) (Q.starProjection.comp P.starProjection).toLinearMap
  let a := |s| * Real.sqrt t
  let b := ‖L‖ * ‖Q.starProjection v‖
  have ht : 0 ≤ t := trace_projection_comp_nonneg Q P
  have hP : ‖P.starProjection (Q.starProjection v)‖ ≤ Real.sqrt t * ‖Q.starProjection v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt ht]
    exact norm_sq_starProjection_comp_le_trace_mul_norm_sq Q P v
  have hAbs : |(2 * s) * L (P.starProjection (Q.starProjection v))| ≤ 2 * a * b := by
    have hL : |L (P.starProjection (Q.starProjection v))| ≤
        ‖L‖ * ‖P.starProjection (Q.starProjection v)‖ := L.le_opNorm _
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    calc
      _ ≤ (2 * |s|) * (‖L‖ * ‖P.starProjection (Q.starProjection v)‖) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ (2 * |s|) * (‖L‖ * (Real.sqrt t * ‖Q.starProjection v‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP (norm_nonneg _)) (by positivity)
      _ = 2 * a * b := by dsimp only [a, b]; ring
  have ha : a ^ 2 = s ^ 2 * t := by simp only [a, mul_pow, sq_abs, Real.sq_sqrt ht]
  have hb : b ^ 2 = ‖L‖ ^ 2 * ‖Q.starProjection v‖ ^ 2 := by simp only [b, mul_pow]
  have hYoung : 2 * a * b ≤ (1 / 2 : ℝ) * a ^ 2 + 2 * b ^ 2 := by
    nlinarith only [sq_nonneg (a - 2 * b)]
  have hLower : -(2 * a * b) ≤ (2 * s) * L (P.starProjection (Q.starProjection v)) :=
    (neg_le_neg hAbs).trans (neg_abs_le _)
  rw [ha, hb] at hYoung
  change (1 / 2 : ℝ) * (s ^ 2 * t) - 2 * (‖L‖ ^ 2 * ‖Q.starProjection v‖ ^ 2) ≤
    s ^ 2 * t + (2 * s) * L (P.starProjection (Q.starProjection v))
  linarith only [hYoung, hLower]

/-- For a compactly supported `C¹` cutoff, the integrated projection
tilt is controlled by the squared height times the squared cutoff gradient. -/
theorem IsMultiplicityOneStationary.integral_cutoffTilt_le_four_integral_cutoffHeight
    {N : ℕ} {M : VarifoldMeasure D} (hM : IsMultiplicityOneStationary N M)
    (c : Vec D) (Q : Submodule ℝ (Vec D)) {ψ : Vec D → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    let μ := weight M
    let A (x : Vec D) := ψ x ^ 2 * LinearMap.trace ℝ (Vec D)
      (Q.starProjection.comp (tangentProjection μ.support x)).toLinearMap
    let B (x : Vec D) := ‖fderiv ℝ ψ x‖ ^ 2 * ‖Q.starProjection (x - c)‖ ^ 2
    Integrable A μ ∧ Integrable B μ ∧ (∫ x, A x ∂μ) ≤ 4 * (∫ x, B x ∂μ) := by
  intro μ A B
  let _ : IsLocallyFiniteMeasure μ := hM.1
  let P (x : Vec D) := Submodule.span ℝ (tangentConeAt ℝ μ.support x)
  let t (x : Vec D) := LinearMap.trace ℝ (Vec D)
    (Q.starProjection.comp (P x).starProjection).toLinearMap
  let φ (x : Vec D) := ψ x ^ 2
  let Z (x : Vec D) := fderiv ℝ φ x ((P x).starProjection (Q.starProjection (x - c)))
  have hφ : ContDiff ℝ 1 φ := hψ.pow 2
  have hφc : HasCompactSupport φ := by
    change HasCompactSupport (ψ ^ 2)
    rw [pow_two]
    exact hψc.mul_right
  have hVar : Integrable (fun x => A x + Z x) μ ∧ (∫ x, A x + Z x ∂μ) = 0 :=
    hM.fixedLinear_cutoff_firstVariation_weight c Q.starProjection hφ hφc
  have htc : ContinuousOn t (regularSet N μ.support) := by
    let e := EuclideanSpace.basisFun (Fin D) ℝ
    have ht : t = fun x => ∑ i, ‖Q.starProjection ((tangentProjection μ.support x) (e i))‖ ^ 2 :=
      funext fun x => trace_starProjection_comp_starProjection_eq_sum_sq Q (P x)
    rw [ht]
    refine continuousOn_finsetSum _ fun i _ => ?_
    have hEval := (ContinuousLinearMap.apply ℝ (Vec D) (e i)).continuous
    exact ((Q.starProjection.continuous.comp hEval).comp_continuousOn
      (continuousOn_tangentProjection_regularSet N μ.support)).norm.pow 2
  have hAmeas : AEStronglyMeasurable A μ := by
    change AEStronglyMeasurable A (weight M)
    rw [hM.weight_eq_regularArea]
    exact (hφ.continuous.continuousOn.mul htc).aestronglyMeasurable
      (measurableSet_regularSet N μ.isClosed_support.measurableSet)
  have hφi : Integrable φ μ := hφ.continuous.integrable_of_hasCompactSupport hφc
  have hAi : Integrable A μ := by
    apply (hφi.const_mul (D : ℝ)).mono' hAmeas
    apply Eventually.of_forall
    intro x
    change ‖ψ x ^ 2 * t x‖ ≤ (D : ℝ) * ψ x ^ 2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (trace_projection_comp_nonneg Q (P x))),
      mul_comm (ψ x ^ 2) (t x)]
    exact mul_le_mul_of_nonneg_right (trace_projection_comp_le_dim Q (P x)) (sq_nonneg _)
  have hBc : Continuous B :=
    ((hψ.continuous_fderiv (by norm_num)).norm.pow 2).mul
      ((Q.starProjection.continuous.comp (continuous_id.sub continuous_const)).norm.pow 2)
  have hBcompact : HasCompactSupport B := by
    apply (hψc.fderiv ℝ).mono'
    intro x hx
    by_contra hn
    exact hx (by simp only [B, image_eq_zero_of_notMem_tsupport hn, norm_zero, zero_pow
      (by decide : (2 : ℕ) ≠ 0), zero_mul])
  have hBi : Integrable B μ := hBc.integrable_of_hasCompactSupport hBcompact
  have hPoint (x : Vec D) : (1 / 2 : ℝ) * A x - 2 * B x ≤ A x + Z x := by
    have hDeriv : fderiv ℝ φ x = (2 * ψ x) • fderiv ℝ ψ x := by
      simpa only [φ, show (2 - 1 : ℕ) = 1 by decide, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using
        (((hψ.differentiable (by norm_num) x).hasFDerivAt).pow 2).fderiv
    simp only [Z, hDeriv, smul_apply, smul_eq_mul]
    exact fixedPlane_cutoff_young Q (P x) (x - c) (ψ x) (fderiv ℝ ψ x)
  have hI := integral_mono ((hAi.const_mul (1 / 2 : ℝ)).sub (hBi.const_mul 2)) hVar.1 hPoint
  change (∫ x, (1 / 2 : ℝ) * A x - 2 * B x ∂μ) ≤ ∫ x, A x + Z x ∂μ at hI
  rw [integral_sub (hAi.const_mul (1 / 2 : ℝ)) (hBi.const_mul 2),
    integral_const_mul, integral_const_mul, hVar.2] at hI
  exact ⟨hAi, hBi, by linarith only [hI]⟩

end Schauder.Analyticity
