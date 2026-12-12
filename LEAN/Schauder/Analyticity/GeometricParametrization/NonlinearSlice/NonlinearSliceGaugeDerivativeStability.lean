import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeImplicitDerivativeEstimate

/-! # Operator-norm control of the differentiated annular intersection -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter
open scoped Topology

/-- Comparing two solved operator equations in every direction gives a bound
on their solution operators. The model operator is invertible, and the bound
uses only the deviations of the two operators and their right-hand sides. -/
theorem norm_sub_le_of_comp_eq_and_operator_bounds
    {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (L : X ≃L[ℝ] Y) {V V₀ : E →L[ℝ] X}
    {B B₀ : E →L[ℝ] Y} {ε δ : ℝ}
    (hV : A.comp V = B) (hV₀ : (L : X →L[ℝ] Y).comp V₀ = B₀)
    (hA : ‖A - (L : X →L[ℝ] Y)‖ ≤ ε) (hB : ‖B - B₀‖ ≤ δ)
    (hsmall : ‖(L.symm : Y →L[ℝ] X)‖ * ε < 1) :
    ‖V - V₀‖ ≤
      ‖(L.symm : Y →L[ℝ] X)‖ * (ε * ‖V₀‖ + δ) /
        (1 - ‖(L.symm : Y →L[ℝ] X)‖ * ε) := by
  let K := ‖(L.symm : Y →L[ℝ] X)‖
  have hK : 0 ≤ K := norm_nonneg _
  have hε : 0 ≤ ε := (norm_nonneg _).trans hA
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hB
  have hden : 0 < 1 - K * ε := sub_pos.mpr hsmall
  apply ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg (mul_nonneg hK (add_nonneg (mul_nonneg hε (norm_nonneg _)) hδ)) hden.le)
  intro w
  have hEq : A (V w) = B w := congrArg (fun T : E →L[ℝ] Y => T w) hV
  have hEq₀ : L (V₀ w) = B₀ w := congrArg (fun T : E →L[ℝ] Y => T w) hV₀
  have hInv : L.symm (B₀ w) = V₀ w := by rw [← hEq₀, L.symm_apply_apply]
  have hBw : ‖B w - B₀ w‖ ≤ δ * ‖w‖ :=
    ((B - B₀).le_opNorm w).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  have hPoint := norm_sub_modelInverse_le_of_operator_and_rhs_bounds A L hEq hA hBw hsmall
  rw [hInv] at hPoint
  change ‖V w - V₀ w‖ ≤ (K * (ε * ‖V₀‖ + δ) / (1 - K * ε)) * ‖w‖
  calc
    ‖V w - V₀ w‖ ≤ K * (ε * ‖V₀ w‖ + δ * ‖w‖) / (1 - K * ε) := hPoint
    _ ≤ K * (ε * (‖V₀‖ * ‖w‖) + δ * ‖w‖) / (1 - K * ε) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (V₀.le_opNorm w) hε) le_rfl) hK) hden.le
    _ = (K * (ε * ‖V₀‖ + δ) / (1 - K * ε)) * ‖w‖ := by ring

/-- A fixed model derivative determines a tolerance for the total derivative
of any nearby residual with a differentiable zero graph. The tolerance is
chosen before the residual, graph, and base point. -/
theorem exists_fderiv_tolerance_for_implicitGraph
    {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X ≃L[ℝ] Y) (D₀ : E × X →L[ℝ] Y)
    (hD₀ : D₀.comp (inr ℝ E X) = (L : X →L[ℝ] Y)) {ζ : ℝ} (hζ : 0 < ζ) :
    let V₀ := (L.symm : Y →L[ℝ] X).comp (-(D₀.comp (inl ℝ E X)))
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {F : E × X → Y} {g : E → X} {t : E} {DF : E × X →L[ℝ] Y} {V : E →L[ℝ] X},
        HasFDerivAt F DF (t, g t) → HasFDerivAt g V t →
        ((fun s => F (s, g s)) =ᶠ[𝓝 t] (fun _ => 0)) → ‖DF - D₀‖ ≤ κ →
        ‖V - V₀‖ ≤ ζ := by
  let V₀ := (L.symm : Y →L[ℝ] X).comp (-(D₀.comp (inl ℝ E X)))
  let K := ‖(L.symm : Y →L[ℝ] X)‖
  let B := K * (‖V₀‖ + 1) + 1
  let κ := min ((1 / 2) / B) ((ζ / 2) / B)
  have hK : 0 ≤ K := norm_nonneg _
  have hB : 0 < B := by
    change 0 < K * (‖V₀‖ + 1) + 1
    positivity
  have hκ : 0 < κ := lt_min (div_pos (by norm_num) hB) (div_pos (half_pos hζ) hB)
  have hκB₁ : κ * B ≤ 1 / 2 := (le_div_iff₀ hB).mp (min_le_left _ _)
  have hκB₂ : κ * B ≤ ζ / 2 := (le_div_iff₀ hB).mp (min_le_right _ _)
  have hKB : K ≤ B := by
    calc
      K = K * 1 := (mul_one K).symm
      _ ≤ K * (‖V₀‖ + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hK
      _ ≤ B := le_add_of_nonneg_right zero_le_one
  have hpre : K * κ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hKB hκ.le).trans (by simpa only [mul_comm B κ] using hκB₁)
  have hsmall : K * κ < 1 := hpre.trans_lt (by norm_num)
  have hnum : K * (κ * ‖V₀‖ + κ) ≤ ζ / 2 := by
    calc
      K * (κ * ‖V₀‖ + κ) = (K * (‖V₀‖ + 1)) * κ := by ring
      _ ≤ B * κ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hκ.le
      _ ≤ ζ / 2 := by simpa only [mul_comm B κ] using hκB₂
  have hquotient : K * (κ * ‖V₀‖ + κ) / (1 - K * κ) ≤ ζ := by
    apply (div_le_iff₀ (sub_pos.mpr hsmall)).mpr
    calc
      K * (κ * ‖V₀‖ + κ) ≤ ζ / 2 := hnum
      _ = ζ * (1 / 2) := by ring
      _ ≤ ζ * (1 - K * κ) :=
        mul_le_mul_of_nonneg_left (by linarith only [hpre]) hζ.le
  have hV₀ : (L : X →L[ℝ] Y).comp V₀ = -(D₀.comp (inl ℝ E X)) := by
    ext w
    change L (L.symm ((-(D₀.comp (inl ℝ E X))) w)) = (-(D₀.comp (inl ℝ E X))) w
    exact L.apply_symm_apply _
  refine ⟨κ, hκ, ?_⟩
  intro F g t DF V hF hg hzero hDF
  have hscale {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m ≤ 1) : ‖DF - D₀‖ * m ≤ κ :=
    (mul_le_mul hDF hm₁ hm₀ hκ.le).trans_eq (mul_one κ)
  have hA : ‖DF.comp (inr ℝ E X) - (L : X →L[ℝ] Y)‖ ≤ κ := by
    rw [← hD₀, ← sub_comp]
    exact (opNorm_comp_le _ _).trans (hscale (norm_nonneg _) (norm_inr_le_one ℝ E X))
  have hB₀ : ‖-(DF.comp (inl ℝ E X)) - (-(D₀.comp (inl ℝ E X)))‖ ≤ κ := by
    rw [show -(DF.comp (inl ℝ E X)) - (-(D₀.comp (inl ℝ E X))) =
      -(DF.comp (inl ℝ E X) - D₀.comp (inl ℝ E X)) by abel, norm_neg, ← sub_comp]
    exact (opNorm_comp_le _ _).trans (hscale (norm_nonneg _) (norm_inl_le_one ℝ E X))
  exact (norm_sub_le_of_comp_eq_and_operator_bounds (DF.comp (inr ℝ E X)) L
    (implicitGraph_fderiv_right_comp_eq_neg_left hF hg hzero) hV₀ hA hB₀ hsmall).trans hquotient

end Schauder.Analyticity
