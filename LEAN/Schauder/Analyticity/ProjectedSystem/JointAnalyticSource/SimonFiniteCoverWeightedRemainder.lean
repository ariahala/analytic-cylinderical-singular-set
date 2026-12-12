import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonWeightedSourceRemainder

/-! # Quadratic estimates in finite angular chart arrays -/

namespace Schauder.Analyticity

open scoped ENNReal NNReal

variable {I : Type*} [Fintype I] {J H : I → Type*}
  [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]
  [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]

/-- Assemble the local source maps in the finite product of angular chart
spaces, using its sup norm. -/
def finiteCoverChartMap (G : ∀ i, J i → H i) (x : ∀ i, J i) : ∀ i, H i :=
  fun i => G i (x i)

/-- A finite family of analytic chart maps is analytic as a chart-array map. -/
theorem analyticAt_finiteCoverChartMap (G : ∀ i, J i → H i) (x : ∀ i, J i)
    (hG : ∀ i, AnalyticAt ℝ (G i) (x i)) :
    AnalyticAt ℝ (finiteCoverChartMap G) x := by
  apply AnalyticAt.pi
  intro i
  exact (hG i).comp ((ContinuousLinearMap.proj (R := ℝ) i).analyticAt x)

/-- Differentiating the chart-array map differentiates each chart on its
own components of the input jet. -/
theorem fderiv_finiteCoverChartMap (G : ∀ i, J i → H i) (x : ∀ i, J i)
    (hG : ∀ i, DifferentiableAt ℝ (G i) (x i)) :
    fderiv ℝ (finiteCoverChartMap G) x =
      ContinuousLinearMap.pi (fun i => (fderiv ℝ (G i) (x i)).comp
        (ContinuousLinearMap.proj (R := ℝ) i)) := by
  let P (i : I) : (∀ j, J j) →L[ℝ] J i := ContinuousLinearMap.proj i
  have h (i : I) : HasFDerivAt (G i ∘ P i) ((fderiv ℝ (G i) (x i)).comp (P i)) x :=
    (hG i).hasFDerivAt.comp x (P i).hasFDerivAt
  exact (hasFDerivAt_pi.mpr h).fderiv

/-- Chartwise subtraction of the constant and linear terms leaves the
assembled chart-array map zero to first order. -/
theorem finiteCoverChartMap_zero_and_fderiv_zero (G : ∀ i, J i → H i)
    (hG : ∀ i, DifferentiableAt ℝ (G i) 0) (h₀ : ∀ i, G i 0 = 0)
    (h₁ : ∀ i, fderiv ℝ (G i) 0 = 0) :
    finiteCoverChartMap G 0 = 0 ∧ fderiv ℝ (finiteCoverChartMap G) 0 = 0 := by
  constructor
  · funext i
    exact h₀ i
  · rw [fderiv_finiteCoverChartMap G 0 hG]
    ext u i
    simp [h₁ i]

/-- One constant and one positive jet radius give both the size and
two-point Hölder estimates for the finite chart array. The constants
are independent of the cylinder radius. -/
theorem exists_finiteCoverChartMap_cylHolder_quadratic (G : ∀ i, J i → H i)
    (hG : ∀ i, ContDiffAt ℝ 2 (G i) 0) (h₀ : ∀ i, G i 0 = 0)
    (h₁ : ∀ i, fderiv ℝ (G i) 0 = 0) :
    ∃ C ≥ 0, ∃ ρ > 0, ∀ {n : ℕ} (α : ℝ≥0) (R B : ℝ), 0 ≤ B → B < ρ →
      (∀ u : Point n → (∀ i, J i), cylHolder α R u ≤ ENNReal.ofReal B →
        cylHolder α R (fun p => finiteCoverChartMap G (u p)) ≤ ENNReal.ofReal (C * B ^ 2)) ∧
      ∀ (u v : Point n → (∀ i, J i)) (D : ℝ), 0 ≤ D →
        cylHolder α R u ≤ ENNReal.ofReal B → cylHolder α R v ≤ ENNReal.ofReal B →
        cylHolder α R (fun p => u p - v p) ≤ ENNReal.ofReal D →
        cylHolder α R (fun p => finiteCoverChartMap G (u p) - finiteCoverChartMap G (v p)) ≤
          ENNReal.ofReal (C * B * D) := by
  let Q := finiteCoverChartMap G
  let P (i : I) : (∀ j, J j) →L[ℝ] J i := ContinuousLinearMap.proj i
  have hComp (i : I) : ContDiffAt ℝ 2 (G i ∘ P i) 0 :=
    (hG i).comp 0 (P i).contDiff.contDiffAt
  have hQ : ContDiffAt ℝ 2 Q 0 := contDiffAt_pi.mpr hComp
  have hQnorm : Q 0 = 0 ∧ fderiv ℝ Q 0 = 0 :=
    finiteCoverChartMap_zero_and_fderiv_zero G (fun i => (hG i).differentiableAt (by simp)) h₀ h₁
  obtain ⟨hQ₀, hQ₁⟩ := hQnorm
  obtain ⟨C, hC, ρ, hρ, h⟩ := exists_taylorRemainder_cylHolder_le_of_contDiffAt hQ
  refine ⟨3 * C, by positivity, ρ, hρ, ?_⟩
  intro n α R B hB hSmall
  have hDiff (u v : Point n → (∀ i, J i)) (D : ℝ) (hD : 0 ≤ D)
      (hu : cylHolder α R u ≤ ENNReal.ofReal B) (hv : cylHolder α R v ≤ ENNReal.ofReal B)
      (huv : cylHolder α R (fun p => u p - v p) ≤ ENNReal.ofReal D) :
      cylHolder α R (fun p => Q (u p) - Q (v p)) ≤ ENNReal.ofReal ((3 * C) * B * D) := by
    simpa only [hQ₀, hQ₁, zero_apply, sub_zero] using
      h α R B D u v hB hSmall hD hu hv huv
  refine ⟨?_, hDiff⟩
  intro u hu
  have hZero : cylHolder α R (fun _ : Point n => (0 : ∀ i, J i)) ≤ ENNReal.ofReal B :=
    (cylHolder_le_of_pointwise α R _ 0 0 (by simp) (by simp)).trans (by simp)
  have hDiffZero : cylHolder α R (fun p => u p - (0 : ∀ i, J i)) ≤ ENNReal.ofReal B := by
    simpa only [sub_zero] using hu
  change cylHolder α R (fun p => Q (u p)) ≤ _
  simpa only [hQ₀, sub_zero, pow_two, mul_assoc] using
    hDiff u (fun _ => 0) B hB hu hZero hDiffZero

/-- Summing the chart Hölder norms costs at most the chart count times the
joint Hölder norm. -/
theorem sum_cylHolder_le_card_mul_of_chartArray {n : ℕ} (α : ℝ≥0) (R : ℝ)
    (u : Point n → (∀ i, H i)) :
    (∑ i, cylHolder α R (fun p => u p i)) ≤
      (Fintype.card I : ℝ≥0∞) * cylHolder α R u := by
  classical
  calc
    _ ≤ ∑ _i : I, cylHolder α R u := by
      apply Finset.sum_le_sum
      intro i _
      let P : (∀ j, H j) →L[ℝ] H i := ContinuousLinearMap.proj i
      have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun x => by
        change ‖x i‖ ≤ 1 * ‖x‖
        simpa only [one_mul] using norm_le_pi_norm x i
      exact cylHolder_comp_contraction_le P hP α R u
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Schauder.Analyticity
