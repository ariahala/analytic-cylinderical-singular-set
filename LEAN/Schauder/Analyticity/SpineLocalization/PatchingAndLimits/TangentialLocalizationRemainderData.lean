import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationMixedSummands
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationRemainderSystem
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyDegreeOne

/-!
# Quantitative data for the near-spine and off-spine remainder estimates
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal

variable {l d n s : ℕ} {Γ : Set (Vec d)}

/-- Axial differencing with a fixed step preserves finiteness of the source norm. -/
theorem cylHolder_tangentialDiffQuot_lt_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ≥0) (t : ℝ) (v : Vec n) {R S : ℝ} (hfit : ‖t • v‖ + R ≤ S)
    {u : Point n → E} (hu : cylHolder α S u < ⊤) :
    cylHolder α R (tangentialDiffQuot t v u) < ⊤ := by
  let B : ℝ≥0 := (cylHolder α S u).toNNReal
  let C : ℝ≥0 := ‖t⁻¹‖₊ * (2 * B)
  let T := spineRescale (t • v) 1
  have hB : cylHolder α S u ≤ (B : ℝ≥0∞) := by
    dsimp [B]
    rw [ENNReal.coe_toNNReal hu.ne]
  have hSup (p : Point n) (hp : p ∈ cylinder n S) : ‖u p‖ ≤ (B : ℝ) :=
    (norm_le_toReal_cylSup (cylSup_lt_top_of_cylHolder_lt_top hu) hp).trans
      (ENNReal.toReal_mono (b := (B : ℝ≥0∞)) ENNReal.coe_ne_top
        ((show cylSup S u ≤ cylHolder α S u from le_self_add).trans hB))
  have hRS : R ≤ S := (le_add_of_nonneg_left (norm_nonneg (t • v))).trans hfit
  have hSub : cylinder n R ⊆ cylinder n S :=
    prod_mono (Ioo_subset_Ioo le_rfl hRS) (Metric.ball_subset_ball hRS)
  have hT : MapsTo T (cylinder n R) (cylinder n S) :=
    mapsTo_spineRescale_cylinder (t • v) zero_lt_one (by simpa only [one_mul] using hfit)
  refine (cylHolder_le_of_pointwise α R (tangentialDiffQuot t v u) C C ?_ ?_).trans_lt ENNReal.coe_lt_top
  · intro p hp
    change ‖t⁻¹ • (u (T p) - u p)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (by rw [two_mul]; exact add_le_add (hSup _ (hT hp)) (hSup _ (hSub hp)))) (norm_nonneg _)
  · intro p hp q hq
    change ‖t⁻¹ • (u (T p) - u p) - t⁻¹ • (u (T q) - u q)‖ ≤ _
    rw [← smul_sub, norm_smul, show u (T p) - u p - (u (T q) - u q) =
      (u (T p) - u (T q)) - (u p - u q) by abel]
    have hShift := norm_sub_of_cylHolder_le hB (hT hp) (hT hq)
    rw [show jointDist (T p) (T q) = jointDist p q by
      simp only [T, jointDist_spineRescale _ zero_le_one, one_mul]] at hShift
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add hShift (norm_sub_of_cylHolder_le hB (hSub hp) (hSub hq)))) (norm_nonneg _)).trans_eq ?_
    simp only [C, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm]
    ring

private theorem remainder_anchor_bounds {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (α B : ℝ≥0) (j : Fin n) (a : ℕ) {R S T δ t ℓ : ℝ} (ht : t ≠ 0)
    (hℓ : 0 ≤ ℓ) (hℓδ : ℓ ≤ δ) (hFitK : ℓ + R ≤ S) (hFitT : |t| + S ≤ T)
    (K : Vec n → ℝ) (hK : Continuous K) (hEven : ∀ b, K (-b) = K b)
    (hPos : ∀ b ∈ Metric.closedBall 0 ℓ, 0 ≤ K b)
    (hMass : (∫ b in Metric.closedBall 0 ℓ, K b) = 1)
    {u : Point n → E} (hu : ContDiffOn ℝ 2 u (cylinder n T))
    (hG : cylHolder α T (fun p => p.1 ^ a • cylGradient u p) ≤ (B : ℝ≥0∞))
    (hJ : cylHolder α T (fun p => p.1 ^ a • weightedHessian u p) ≤ (B : ℝ≥0∞)) :
    let e := tangentialDiffQuotRemainder ℓ K t (EuclideanSpace.single j 1) u
    (∀ p ∈ cylinder n R, ‖p.1 ^ a • e p‖ ≤ (B : ℝ) * δ ^ (α : ℝ)) ∧
    (∀ p ∈ cylinder n R,
      ‖e p‖ ≤ (n : ℝ) ^ 2 * (B : ℝ) * δ ^ (1 + (α : ℝ)) / p.1 ^ (a + 1)) := by
  intro e
  constructor
  · intro p hp
    exact (norm_weighted_tangentialDiffQuotRemainder_le α B j a ht hℓ K hK
      hPos hMass hFitK hFitT (hu.of_le (by norm_num))
      (fun x hx y hy => norm_sub_of_cylHolder_le hG hx hy) p hp).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hℓ hℓδ α.coe_nonneg) B.coe_nonneg)
  · intro p hp
    have hFit : ℓ + |t| + R ≤ T := by linarith only [hFitK, hFitT]
    refine (norm_tangentialDiffQuotRemainder_le_radial_hessian α B j a ht hℓ K hK hEven
      hPos hMass hFit hu (fun x hx y hy => norm_sub_of_cylHolder_le hJ hx hy) p hp).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hℓ hℓδ (add_nonneg zero_le_one α.coe_nonneg))
        (mul_nonneg (sq_nonneg _) B.coe_nonneg)) (pow_nonneg (show 0 ≤ p.1 from hp.1.1.le) _)

set_option maxHeartbeats 1500000 in
/-- The value bounds for the three near-spine anchors and for their
off-spine counterparts. Each bound uses the same original mixed seminorm. -/
theorem localization_remainder_anchor_bounds
    (A : LinkAtlas l Γ) (k : ℕ) (α B : ℝ≥0) (j : Fin n)
    {R S T δ t ℓ : ℝ} (ht : t ≠ 0) (hδ : 0 < δ)
    (hℓ : 0 ≤ ℓ) (hℓδ : ℓ ≤ δ) (hFitK : ℓ + R ≤ S) (hFitT : |t| + S ≤ T)
    (K : Vec n → ℝ) (hK : Continuous K) (hEven : ∀ a, K (-a) = K a)
    (hPos : ∀ a ∈ Metric.closedBall 0 ℓ, 0 ≤ K a)
    (hMass : (∫ a in Metric.closedBall 0 ℓ, K a) = 1)
    (zH : Point n → LinkSobolev A s) (z₀ : Point n → Vec d)
    (z₁ : Point n → ↥(linkDegreeOneSubspace A k))
    (U : Point n → LinkTensorSobolev A 1 s)
    (M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
    (H : Point n → LinkTensorSobolev A 2 s)
    (hzH : ContDiffOn ℝ 2 zH (cylinder n T))
    (hz₀ : ContDiffOn ℝ 2 z₀ (cylinder n T))
    (hz₁ : ContDiffOn ℝ 2 z₁ (cylinder n T))
    (hX : cylMinimalXOn A k α 1 (cylinder n T) zH z₀ z₁ U M H ≤ (B : ℝ≥0∞)) :
    let v : Vec n := EuclideanSpace.single j 1
    let eH := tangentialDiffQuotRemainder ℓ K t v zH
    let e₀ := tangentialDiffQuotRemainder ℓ K t v z₀
    let e₁ := tangentialDiffQuotRemainder ℓ K t v z₁
    let Aₘ := (B : ℝ) * δ ^ (α : ℝ)
    let Bₘ := (n : ℝ) ^ 2 * (B : ℝ) * δ ^ (1 + (α : ℝ))
    (∀ p ∈ cylinder n R, ‖eH p‖ ≤ Aₘ ∧ ‖e₀ p‖ ≤ Aₘ ∧ ‖p.1 • e₁ p‖ ≤ Aₘ) ∧
    (∀ p ∈ cylinder n R, ‖p.1⁻¹ • eH p‖ ≤ Bₘ / p.1 ^ 2 ∧
      ‖e₀ p‖ ≤ Bₘ / p.1 ∧ ‖e₁ p‖ ≤ Bₘ / p.1 ^ 2) := by
  let : CompleteSpace (LinkSobolev A s) :=
    (isClosed_closure : IsClosed (linkSobolevSubspace A s : Set (LinkJetL2 A s))).completeSpace_coe
  intro v eH e₀ e₁ Aₘ Bₘ
  obtain ⟨_, hG, hJ, hG₀, hJ₀, _, hG₁, hJ₁⟩ := cylMinimalXOn_summands_le A k α T hX
  have hGH := (cylHolder_fst_le α T (cylGradient zH) U).trans hG
  have hJH := (cylHolder_fst_le α T (weightedHessian zH)
    (fun p => WithLp.toLp 2 (M p, WithLp.toLp 2 (M p, H p)))).trans hJ
  obtain ⟨hNearH, hFarH⟩ := remainder_anchor_bounds α B j 0 ht hℓ hℓδ hFitK hFitT K hK hEven hPos hMass hzH
    (by simpa only [pow_zero, one_smul] using hGH) (by simpa only [pow_zero, one_smul] using hJH)
  obtain ⟨hNear₀, hFar₀⟩ := remainder_anchor_bounds α B j 0 ht hℓ hℓδ hFitK hFitT K hK hEven hPos hMass hz₀
    (by simpa only [pow_zero, one_smul] using hG₀) (by simpa only [pow_zero, one_smul] using hJ₀)
  obtain ⟨hNear₁, hFar₁⟩ := remainder_anchor_bounds α B j 1 ht hℓ hℓδ hFitK hFitT K hK hEven hPos hMass hz₁
    (by
      simp only [pow_one]
      change cylHolder α T (rCylGradient z₁) ≤ (B : ℝ≥0∞)
      exact hG₁)
    (by
      simp only [pow_one]
      change cylHolder α T (rSqCylHessian z₁) ≤ (B : ℝ≥0∞)
      exact hJ₁)
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · exact ⟨by simpa only [pow_zero, one_smul] using hNearH p hp,
      by simpa only [pow_zero, one_smul] using hNear₀ p hp,
      by simpa only [pow_one] using hNear₁ p hp⟩
  · refine ⟨?_, by simpa only [zero_add, pow_one] using hFar₀ p hp, hFar₁ p hp⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.1.1.le)]
    calc
      _ ≤ p.1⁻¹ * (Bₘ / p.1) :=
        mul_le_mul_of_nonneg_left (by simpa only [zero_add, pow_one] using hFarH p hp)
          (inv_nonneg.mpr hp.1.1.le)
      _ = _ := by field_simp [hp.1.1.ne']

end Schauder.Analyticity
