import Schauder.Analyticity.ProjectedSystem.WeakSpineEquations.StationaryLowModeTruncatedGreen
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationWeakTranslation
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationWeakDegreeOne

/-!
# Classical-to-weak equations for vector-valued low modes

The classical equations and bounded annular data give the exact weak
premises of the translation and degree-one estimates.
-/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem lowModeDirDeriv_comp (L : E →L[ℝ] ℝ) (v : Point n) {u : Point n → E}
    {p : Point n} (hu : DifferentiableAt ℝ u p) :
    dirDeriv v (L ∘ u) p = L (dirDeriv v u p) := by
  simp only [dirDeriv, L.fderiv_comp_left hu, ContinuousLinearMap.comp_apply]

private theorem lowModeSecondDirDeriv_comp (L : E →L[ℝ] ℝ) (v : Point n) {u : Point n → E}
    {p : Point n} (hu : ContDiffAt ℝ 2 u p) :
    dirDeriv v (dirDeriv v (L ∘ u)) p = L (dirDeriv v (dirDeriv v u) p) := by
  have he : dirDeriv v (L ∘ u) =ᶠ[𝓝 p] L ∘ dirDeriv v u := by
    filter_upwards [hu.eventually (by norm_num)] with q hq
    exact lowModeDirDeriv_comp L v (hq.differentiableAt (by norm_num))
  have hD : DifferentiableAt ℝ (dirDeriv v u) p :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  change fderiv ℝ (dirDeriv v (L ∘ u)) p v = _
  rw [he.fderiv_eq]
  exact lowModeDirDeriv_comp L v hD

private theorem lowModeRadial_norm_le_gradient (b : ℕ) (u : Point n → E) (p : Point n) :
    ‖p.1 ^ b • dirDeriv (radialDir n) u p‖ ≤ ‖p.1 ^ b • cylGradient u p‖ := by
  have h := PiLp.norm_apply_le (p.1 ^ b • cylGradient u p) (0 : Fin (n + 1))
  simpa only [cylGradient, PiLp.smul_apply, WithLp.ofLp_toLp, coordDir, Fin.cases_zero] using h

private theorem lowModeWeightedDerivative_comp_bound (L : E →L[ℝ] ℝ) (b : ℕ)
    {u : Point n → E} {D : ℝ} {p : Point n}
    (hp : 0 < p.1) (hu : DifferentiableAt ℝ u p)
    (hD : ‖p.1 ^ b • cylGradient u p‖ ≤ D) :
    p.1 ^ b * ‖dirDeriv (radialDir n) (L ∘ u) p‖ ≤ ‖L‖ * D := by
  rw [lowModeDirDeriv_comp L _ hu, ← Real.norm_of_nonneg (pow_nonneg hp.le b), ← norm_smul,
    ← map_smul]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((lowModeRadial_norm_le_gradient b u p).trans hD) (norm_nonneg L))

private theorem lowMode_testIntegral_eq {R : ℝ} {k j : ℕ} (hj : (j : ℤ) = (k : ℤ) - 1)
    (u : Point n → ℝ) (f : Point n → ℝ) :
    (∫ p in cylinder n R, p.1 ^ j * (f p * u p)) =
      ∫ p in cylinder n R, u p * f p * p.1 ^ ((k : ℤ) - 1) := by
  apply setIntegral_congr_fun (isOpen_Ioo.prod Metric.isOpen_ball).measurableSet
  intro p _
  change p.1 ^ j * (f p * u p) = u p * f p * p.1 ^ ((k : ℤ) - 1)
  rw [← hj, zpow_natCast]
  ring

/-- Bounded translation data and an unweighted cylinder-gradient bound
give the repository's translation weak equation. -/
theorem translation_weak_on_of_classical {k d : ℕ} {R : ℝ} (hR : 0 < R) (hk : 2 ≤ k) {z Q : Point n → Vec d}
    (hz : ContDiffOn ℝ 2 z (cylinder n R)) {U D C : ℝ}
    (hU : ∀ p ∈ cylinder n R, ‖z p‖ ≤ U)
    (hD : ∀ p ∈ cylinder n R, ‖cylGradient z p‖ ≤ D)
    (hQ : ∀ p ∈ cylinder n R, ‖Q p‖ ≤ C)
    (hEq : ∀ p ∈ cylinder n R, translationOp k z p = p.1⁻¹ • Q p) :
    translation_weak_on k R z Q := by
  intro φ _ i
  let L : Vec d →L[ℝ] ℝ := EuclideanSpace.proj i
  have hOpen : IsOpen (cylinder n R) := isOpen_Ioo.prod Metric.isOpen_ball
  have hzAt (p : Point n) (hp : p ∈ cylinder n R) : ContDiffAt ℝ 2 z p :=
    hz.contDiffAt (hOpen.mem_nhds hp)
  have hOp (p : Point n) (hp : p ∈ cylinder n R) :
      lowModeOp (k - 1) (L ∘ z) p = (p.1 ^ 1)⁻¹ * (L ∘ Q) p := by
    rw [← translationOp_eq_lowModeOp (by omega : 1 ≤ k)]
    calc
      translationOp k (L ∘ z) p = L (translationOp k z p) := by
        simp only [translationOp, lowModeSecondDirDeriv_comp L _ (hzAt p hp),
          lowModeDirDeriv_comp L _ ((hzAt p hp).differentiableAt (by norm_num)),
          map_smul, map_sum, map_add]
      _ = (p.1 ^ 1)⁻¹ * (L ∘ Q) p := by
        simp only [hEq p hp, map_smul, smul_eq_mul, pow_one, Function.comp_apply]
  have hW := lowMode_weakIntegral_of_classical (m := k - 1) (a := 1) (b := 0)
    (by omega) (by omega) hR
    (L.contDiff.comp_contDiffOn hz)
    (fun p hp => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hU p hp) (norm_nonneg L)))
    (fun p hp => lowModeWeightedDerivative_comp_bound L 0 hp.1.1
      ((hzAt p hp).differentiableAt (by norm_num)) (by simpa only [pow_zero, one_smul] using hD p hp))
    (fun p hp => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hQ p hp) (norm_nonneg L)))
    hOp φ
  rw [← translationOp_eq_lowModeOp (by omega : 1 ≤ k)] at hW
  have hLeft := lowMode_testIntegral_eq (R := R) (k := k) (j := k - 1) (n := n)
    (by omega) (L ∘ z) (translationOp k fun p => φ p)
  have hRight :
      (∫ p in cylinder n R, p.1 ^ (k - 1 - 1) * (φ p * Q p i)) =
        ∫ p in cylinder n R, Q p i * φ p * p.1 ^ ((k : ℤ) - 2) := by
    apply setIntegral_congr_fun hOpen.measurableSet
    intro p _
    change p.1 ^ (k - 1 - 1) * (φ p * Q p i) = Q p i * φ p * p.1 ^ ((k : ℤ) - 2)
    rw [← (show ((k - 1 - 1 : ℕ) : ℤ) = (k : ℤ) - 2 by omega), zpow_natCast]
    ring
  exact hLeft.symm.trans (hW.trans hRight)

/-- The unit-cylinder specialization. -/
theorem translation_weak_of_classical {k d : ℕ} (hk : 2 ≤ k) {z Q : Point n → Vec d}
    (hz : ContDiffOn ℝ 2 z (cylinder n 1)) {U D C : ℝ}
    (hU : ∀ p ∈ cylinder n 1, ‖z p‖ ≤ U)
    (hD : ∀ p ∈ cylinder n 1, ‖cylGradient z p‖ ≤ D)
    (hQ : ∀ p ∈ cylinder n 1, ‖Q p‖ ≤ C)
    (hEq : ∀ p ∈ cylinder n 1, translationOp k z p = p.1⁻¹ • Q p) :
    translation_weak k z Q :=
  translation_weak_on_of_classical (by norm_num : 0 < (1 : ℝ)) hk hz hU hD hQ hEq

/-- Bounded degree-one data and a radius-weighted cylinder-gradient bound
give the repository's degree-one weak equation for every scalar functional. -/
theorem degree_one_weak_on_of_classical {k : ℕ} {R : ℝ} (hR : 0 < R) (hk : 1 ≤ k) {z Q : Point n → E}
    (hz : ContDiffOn ℝ 2 z (cylinder n R)) {U D C : ℝ}
    (hU : ∀ p ∈ cylinder n R, ‖z p‖ ≤ U)
    (hD : ∀ p ∈ cylinder n R, ‖p.1 • cylGradient z p‖ ≤ D)
    (hQ : ∀ p ∈ cylinder n R, ‖Q p‖ ≤ C)
    (hEq : ∀ p ∈ cylinder n R, degreeOneOp k z p = (p.1 ^ 2)⁻¹ • Q p) :
    degree_one_weak_on k R z Q := by
  intro φ _ L
  have hOpen : IsOpen (cylinder n R) := isOpen_Ioo.prod Metric.isOpen_ball
  have hzAt (p : Point n) (hp : p ∈ cylinder n R) : ContDiffAt ℝ 2 z p :=
    hz.contDiffAt (hOpen.mem_nhds hp)
  have hOp (p : Point n) (hp : p ∈ cylinder n R) :
      lowModeOp (k + 1) (L ∘ z) p = (p.1 ^ 2)⁻¹ * (L ∘ Q) p := by
    rw [← degreeOneOp_eq_lowModeOp]
    calc
      degreeOneOp k (L ∘ z) p = L (degreeOneOp k z p) := by
        simp only [degreeOneOp, lowModeSecondDirDeriv_comp L _ (hzAt p hp),
          lowModeDirDeriv_comp L _ ((hzAt p hp).differentiableAt (by norm_num)),
          map_smul, map_sum, map_add]
      _ = (p.1 ^ 2)⁻¹ * (L ∘ Q) p := by
        simp only [hEq p hp, map_smul, smul_eq_mul, Function.comp_apply]
  have hW := lowMode_weakIntegral_of_classical (m := k + 1) (a := 2) (b := 1)
    (by omega) (by omega) hR
    (L.contDiff.comp_contDiffOn hz)
    (fun p hp => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hU p hp) (norm_nonneg L)))
    (fun p hp => lowModeWeightedDerivative_comp_bound L 1 hp.1.1
      ((hzAt p hp).differentiableAt (by norm_num)) (by simpa only [pow_one] using hD p hp))
    (fun p hp => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hQ p hp) (norm_nonneg L)))
    hOp φ
  rw [← degreeOneOp_eq_lowModeOp] at hW
  have hLeft :
      (∫ p in cylinder n R, L (z p) * degreeOneOp k (fun q => φ q) p * p.1 ^ (k + 1)) =
        ∫ p in cylinder n R, p.1 ^ (k + 1) * (degreeOneOp k (fun q => φ q) p * L (z p)) := by
    apply setIntegral_congr_fun hOpen.measurableSet
    intro p _
    ring
  have hRight :
      (∫ p in cylinder n R, p.1 ^ (k + 1 - 2) * (φ p * L (Q p))) =
        ∫ p in cylinder n R, L (Q p) * φ p * p.1 ^ ((k : ℤ) - 1) := by
    apply setIntegral_congr_fun hOpen.measurableSet
    intro p _
    change p.1 ^ (k + 1 - 2) * (φ p * L (Q p)) = L (Q p) * φ p * p.1 ^ ((k : ℤ) - 1)
    rw [← (show ((k + 1 - 2 : ℕ) : ℤ) = (k : ℤ) - 1 by omega), zpow_natCast]
    ring
  exact hLeft.trans (hW.trans hRight)
/-- The unit-cylinder specialization. -/
theorem degree_one_weak_of_classical {k : ℕ} (hk : 1 ≤ k) {z Q : Point n → E}
    (hz : ContDiffOn ℝ 2 z (cylinder n 1)) {U D C : ℝ}
    (hU : ∀ p ∈ cylinder n 1, ‖z p‖ ≤ U)
    (hD : ∀ p ∈ cylinder n 1, ‖p.1 • cylGradient z p‖ ≤ D)
    (hQ : ∀ p ∈ cylinder n 1, ‖Q p‖ ≤ C)
    (hEq : ∀ p ∈ cylinder n 1, degreeOneOp k z p = (p.1 ^ 2)⁻¹ • Q p) :
    degree_one_weak k z Q :=
  degree_one_weak_on_of_classical (by norm_num : 0 < (1 : ℝ)) hk hz hU hD hQ hEq


end

end Schauder.Analyticity
