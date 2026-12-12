import Schauder.Analysis.Holder.CylinderHolderContraction
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationMixedSummands
import Schauder.Estimates.DegreeOne.Reduction.DegreeOneWeightedProducts
import Schauder.Estimates.FixedDomain.Minimal.Tensor.LinkTensorDerivative
import Schauder.Estimates.FixedDomain.Minimal.Tensor.LinkTensorMetric

/-! # Recovering the high-mode trace norm from angular tensor jets -/

namespace Schauder.Analyticity

open Set
open scoped BigOperators ENNReal NNReal

noncomputable section

variable {l d s n : ℕ} {Γ : Set (Vec d)}

/-- A bound for the Hilbert sum of the angular jet coordinates by their
largest individual bound. -/
def linkSobolevSecondDerivativeRecoveryConstant (A : LinkAtlas l Γ) (s : ℕ) : ℝ≥0 :=
  (Real.sqrt (Fintype.card (LinkJetIndex A (s + 2)) : ℝ)).toNNReal

/-- The lower angular jet controls the low orders and the covariant second
derivative controls every order at least two in the higher angular jet. -/
theorem norm_linkSobolev_le_of_lower_covariantSecond
    (A : LinkAtlas l Γ) (hsphere : ∀ a : Γ, ‖a.val‖ = 1) (hs : 1 ≤ s)
    (v : LinkSobolev A (s + 2)) :
    ‖v‖ ≤ (linkSobolevSecondDerivativeRecoveryConstant A s : ℝ) *
      (‖lowerLinkSobolevCLM A (show s ≤ s + 2 by omega) v‖ +
        ‖linkTensorDerivativeCLM A hsphere 2 s v‖) := by
  let L := lowerLinkSobolevCLM A (show s ≤ s + 2 by omega)
  let T := linkTensorDerivativeCLM A hsphere 2 s
  let B := ‖L v‖ + ‖T v‖
  have hB : 0 ≤ B := add_nonneg (norm_nonneg (L v)) (norm_nonneg (T v))
  have hCoord (t : LinkJetIndex A (s + 2)) : ‖v.val t‖ ≤ B := by
    rcases t with ⟨⟨j, hj⟩, i, a⟩
    by_cases hjlow : j ≤ s
    · let t₀ : LinkJetIndex A s := ⟨⟨j, by omega⟩, i, a⟩
      have h := PiLp.norm_apply_le (L v).val t₀
      change ‖v.val ⟨⟨j, hj⟩, i, a⟩‖ ≤ ‖L v‖ at h
      exact h.trans (le_add_of_nonneg_right (norm_nonneg (T v)))
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
      let t₂ : LinkTensorJetIndex A 2 s := ⟨⟨j', by omega⟩, i, a⟩
      have h := PiLp.norm_apply_le (T v).val t₂
      change ‖v.val ⟨⟨2 + j', hj⟩, i, a⟩‖ ≤ ‖T v‖ at h
      exact h.trans (le_add_of_nonneg_left (norm_nonneg (L v)))
  change ‖v‖ ≤ (linkSobolevSecondDerivativeRecoveryConstant A s : ℝ) * B
  rw [linkSobolevSecondDerivativeRecoveryConstant, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  calc
    ‖v‖ = Real.sqrt (∑ t : LinkJetIndex A (s + 2), ‖v.val t‖ ^ 2) :=
      PiLp.norm_eq_of_L2 v.val
    _ ≤ Real.sqrt (∑ _t : LinkJetIndex A (s + 2), B ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun t _ => (sq_le_sq₀ (norm_nonneg _) hB).mpr (hCoord t))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB]

private theorem norm_le_of_cylHolder_le {E : Type*} [NormedAddCommGroup E]
    {α B : ℝ≥0} {R : ℝ} {w : Point n → E} (h : cylHolder α R w ≤ (B : ℝ≥0∞))
    {p : Point n} (hp : p ∈ cylinder n R) : ‖w p‖ ≤ (B : ℝ) := by
  have hSup : cylSup R w ≤ (B : ℝ≥0∞) := (le_self_add : cylSup R w ≤ cylHolder α R w).trans h
  exact (norm_le_toReal_cylSup (hSup.trans_lt ENNReal.coe_lt_top) hp).trans
    (by simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top hSup)

/-- Control of the lower angular order and the covariant Hessian gives
joint cylinder Hölder control at the higher angular order. -/
theorem cylHolder_highOrder_le_of_lower_covariantSecond
    (A : LinkAtlas l Γ) (hsphere : ∀ a : Γ, ‖a.val‖ = 1) (hs : 1 ≤ s)
    {α B₀ B₂ : ℝ≥0} {R : ℝ} {Q : Point n → LinkSobolev A (s + 2)}
    (h₀ : cylHolder α R (lowerLinkSobolevCLM A (show s ≤ s + 2 by omega) ∘ Q) ≤ (B₀ : ℝ≥0∞))
    (h₂ : cylHolder α R (linkTensorDerivativeCLM A hsphere 2 s ∘ Q) ≤ (B₂ : ℝ≥0∞)) :
    let M := linkSobolevSecondDerivativeRecoveryConstant A s * (B₀ + B₂)
    cylHolder α R Q ≤ ((M + M : ℝ≥0) : ℝ≥0∞) := by
  let L := lowerLinkSobolevCLM A (show s ≤ s + 2 by omega)
  let T := linkTensorDerivativeCLM A hsphere 2 s
  let K := linkSobolevSecondDerivativeRecoveryConstant A s
  let B := K * (B₀ + B₂)
  change cylHolder α R Q ≤ ((B + B : ℝ≥0) : ℝ≥0∞)
  refine cylHolder_le_of_pointwise α R Q B B ?_ ?_
  · intro p hp
    have hL : ‖L (Q p)‖ ≤ (B₀ : ℝ) := norm_le_of_cylHolder_le h₀ hp
    have hT : ‖T (Q p)‖ ≤ (B₂ : ℝ) := norm_le_of_cylHolder_le h₂ hp
    exact (norm_linkSobolev_le_of_lower_covariantSecond A hsphere hs (Q p)).trans
      (mul_le_mul_of_nonneg_left (add_le_add hL hT) K.coe_nonneg)
  · intro p hp q hq
    have hL : ‖L (Q p) - L (Q q)‖ ≤ (B₀ : ℝ) * jointDist p q ^ (α : ℝ) :=
      norm_sub_of_cylHolder_le h₀ hp hq
    have hT : ‖T (Q p) - T (Q q)‖ ≤ (B₂ : ℝ) * jointDist p q ^ (α : ℝ) :=
      norm_sub_of_cylHolder_le h₂ hp hq
    calc
      ‖Q p - Q q‖ ≤ (K : ℝ) * (‖L (Q p - Q q)‖ + ‖T (Q p - Q q)‖) :=
        norm_linkSobolev_le_of_lower_covariantSecond A hsphere hs (Q p - Q q)
      _ ≤ (K : ℝ) * ((B₀ : ℝ) * jointDist p q ^ (α : ℝ) +
          (B₂ : ℝ) * jointDist p q ^ (α : ℝ)) := by
        simp only [map_sub]
        exact mul_le_mul_of_nonneg_left (add_le_add hL hT) K.coe_nonneg
      _ = _ := by
        simp only [B, NNReal.coe_mul, NNReal.coe_add]
        ring

private theorem cylHolder_snd_le_of_L2_pair {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (α : ℝ≥0) (R : ℝ) (u : Point n → E) (v : Point n → F) :
    cylHolder α R v ≤ cylHolder α R (fun p => WithLp.toLp 2 (u p, v p)) := by
  unfold cylHolder cylSup
  apply add_le_add
  · refine iSup_mono fun p => ENNReal.ofReal_le_ofReal ?_
    exact WithLp.norm_snd_le E (WithLp.toLp 2 (u p, v p))
  · refine iSup_mono fun p => iSup_mono fun q => iSup_mono fun _ => ENNReal.ofReal_le_ofReal ?_
    exact div_le_div_of_nonneg_right
      (WithLp.norm_snd_le E (WithLp.toLp 2 (u p, v p) - WithLp.toLp 2 (u q, v q)))
      (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _)

set_option maxHeartbeats 600000 in
/-- The mixed estimate controls the high normalized field in angular order
`s+2` when the selected angular–angular tensor is its covariant Hessian
plus the metric multiplied by the radial derivative. -/
theorem cylHolder_highNormalized_le_of_cylMinimalXOn
    (A : LinkAtlas l Γ) (hsphere : ∀ a : Γ, ‖a.val‖ = 1) (hs : 2 ≤ s)
    (k : ℕ) (α : ℝ≥0) (R : ℝ) {B : ℝ≥0}
    {zH : Point n → LinkSobolev A s} {z₀ : Point n → Vec d}
    {z₁ : Point n → ↥(linkDegreeOneSubspace A k)}
    {U : Point n → LinkTensorSobolev A 1 s}
    {M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)}
    {H : Point n → LinkTensorSobolev A 2 s} {Q : Point n → LinkSobolev A (s + 2)}
    (hX : cylMinimalXOn A k α 1 (cylinder n R) zH z₀ z₁ U M H ≤ (B : ℝ≥0∞))
    (hLower : ∀ p ∈ cylinder n R,
      lowerLinkSobolevCLM A (show s ≤ s + 2 by omega) (Q p) = p.1⁻¹ • zH p)
    (hHessian : ∀ p ∈ cylinder n R, H p = linkTensorDerivativeCLM A hsphere 2 s (Q p) +
      metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) zH p)) :
    let T := B + (d : ℝ≥0) * B
    let K := linkSobolevSecondDerivativeRecoveryConstant A s * (B + (T + T))
    cylHolder α R Q ≤ ((K + K : ℝ≥0) : ℝ≥0∞) := by
  let _ : NormedSpace ℝ (PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A s)) :=
    PiLp.normedSpace 2 ℝ (fun _ : Fin (n + 1) => LinkSobolev A s)
  obtain ⟨hQlow, hG, hH, _, _, _, _, _⟩ := cylMinimalXOn_summands_le A k α R hX
  have hQ : cylHolder α R (lowerLinkSobolevCLM A (show s ≤ s + 2 by omega) ∘ Q) ≤ (B : ℝ≥0∞) :=
    (cylHolder_congr α R (fun p hp => hLower p hp)).trans_le hQlow
  have hG₀ := (cylHolder_fst_le α R (cylGradient zH) U).trans hG
  let P : PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A s) →L[ℝ] LinkSobolev A s := PiLp.proj 2 _ 0
  have hP : ‖P‖ ≤ 1 := by
    apply P.opNorm_le_bound zero_le_one
    intro x
    simpa only [P, PiLp.proj_apply, one_mul] using PiLp.norm_apply_le x 0
  have hR : cylHolder α R (dirDeriv (radialDir n) zH) ≤ (B : ℝ≥0∞) :=
    (cylHolder_comp_contraction_le P hP α R (cylGradient zH)).trans hG₀
  have hH₁ := (cylHolder_snd_le_of_L2_pair α R (weightedHessian zH)
    (fun p => WithLp.toLp 2 (M p, WithLp.toLp 2 (M p, H p)))).trans hH
  have hH₂ := (cylHolder_snd_le_of_L2_pair α R M
    (fun p => WithLp.toLp 2 (M p, H p))).trans hH₁
  have hH₃ := (cylHolder_snd_le_of_L2_pair α R M H).trans hH₂
  let G := metricLinkTensorCLM A hsphere s
  have hGnorm : ‖G‖ ≤ ((d : ℝ≥0) : ℝ) := by
    exact_mod_cast norm_metricLinkTensorCLM_le A hsphere s
  have hEq : EqOn (linkTensorDerivativeCLM A hsphere 2 s ∘ Q)
      (fun p => H p - G (dirDeriv (radialDir n) zH p)) (cylinder n R) := by
    intro p hp
    change linkTensorDerivativeCLM A hsphere 2 s (Q p) = H p - G (dirDeriv (radialDir n) zH p)
    rw [hHessian p hp, add_sub_cancel_right]
  have hT := degree_one_cylHolder_sub_correction G hGnorm hH₃ hR hEq
  exact cylHolder_highOrder_le_of_lower_covariantSecond A hsphere (by omega) hQ hT

end

end Schauder.Analyticity
