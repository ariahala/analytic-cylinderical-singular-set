import Schauder.Analyticity.Deduction.SpineTraces.HighModeTraceSobolevRecovery
import Schauder.Analyticity.Deduction.SpineTraces.LowModeTangentialTraceBounds
import Schauder.Analyticity.Deduction.SpineTraces.TraceFromTangentialHolderJets

/-! # Analyticity of the high angular spine trace -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff ENNReal NNReal Topology

variable {l d n s : ℕ} {Γ : Set (Vec d)}

/-- The high angular trace is analytic in Sobolev order `s+2` if the
coordinate factorial bounds hold with the actual covariant Hessian and
radial metric term on the same differentiated fields. -/
theorem analytic_highModeTrace_of_factorial_cylMinimalXOn
    (A : LinkAtlas l Γ) (hsphere : ∀ a : Γ, ‖a.val‖ = 1) (hs : 2 ≤ s)
    (k : ℕ) {α : ℝ≥0} {R C L : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hC : 0 ≤ C) (hL : 0 < L)
    {zH : Point n → LinkSobolev A s}
    {z₀ : Point n → Vec d} {z₁ : Point n → ↥(linkDegreeOneSubspace A k)}
    {Q : Point n → LinkSobolev A (s + 2)} {t : Vec n → LinkSobolev A (s + 2)}
    (hQ : ContDiffOn ℝ ∞ Q (cylinder n R))
    (ht : ∀ y ∈ ball 0 R, Tendsto (fun r => Q (r, y)) (𝓝[Ioo 0 R] 0) (𝓝 (t y)))
    (hX : ∀ (m : ℕ) (j : Fin m → Fin n),
      let Z := cylinderTangentialCoordinateDeriv m j zH
      let Qm := cylinderTangentialCoordinateDeriv m j Q
      ∃ (U : Point n → LinkTensorSobolev A 1 s)
        (M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
        (H : Point n → LinkTensorSobolev A 2 s),
        cylMinimalXOn A k α 1 (cylinder n R) Z
          (cylinderTangentialCoordinateDeriv m j z₀)
          (cylinderTangentialCoordinateDeriv m j z₁) U M H ≤
            ENNReal.ofReal (C * L ^ m * (m.factorial : ℝ)) ∧
        (∀ p ∈ cylinder n R,
          lowerLinkSobolevCLM A (show s ≤ s + 2 by omega) (Qm p) = p.1⁻¹ • Z p) ∧
        (∀ p ∈ cylinder n R, H p = linkTensorDerivativeCLM A hsphere 2 s (Qm p) +
          metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) Z p))) :
    AnalyticOnNhd ℝ t (ball 0 R) := by
  let _ : CompleteSpace (LinkSobolev A (s + 2)) :=
    (isClosed_closure :
      IsClosed (linkSobolevSubspace A (s + 2) : Set (LinkJetL2 A (s + 2)))).completeSpace_coe
  let B (m : ℕ) := C * L ^ m * (m.factorial : ℝ)
  have hB (m : ℕ) : 0 ≤ B m :=
    mul_nonneg (mul_nonneg hC (pow_nonneg hL.le _)) (Nat.cast_nonneg _)
  let K : ℝ := 2 * (linkSobolevSecondDerivativeRecoveryConstant A s : ℝ) *
    (1 + 2 * (1 + (d : ℝ)))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hPair (r : ℝ) : ContDiff ℝ ∞ (fun y : Vec n => (r, y)) :=
    contDiff_const.prodMk contDiff_id
  have hSlice (r : ℝ) (hr : r ∈ Ioo 0 R) :
      ContDiffOn ℝ ∞ (fun y => Q (r, y)) (ball 0 R) :=
    hQ.comp (hPair r).contDiffOn fun _ hy => ⟨hr, hy⟩
  apply analyticOnNhd_of_spineCoordinateCylHolder_factorial (C := K * C) hR hα hL hSlice ht
    (fun m => K * B m) (fun m => mul_nonneg hK (hB m))
  · intro m j
    obtain ⟨U, M, H, hMix, hLower, hHess⟩ := hX m j
    let b := (B m).toNNReal
    have hb : (b : ℝ) = B m := Real.coe_toNNReal _ (hB m)
    have hb' : (b : ℝ≥0∞) = ENNReal.ofReal (B m) := by
      rw [← hb, ENNReal.ofReal_coe_nnreal]
    have h := cylHolder_highNormalized_le_of_cylMinimalXOn A hsphere hs k α R
      (hMix.trans_eq hb'.symm) hLower hHess
    refine (cylHolder_congr α R (fun p hp =>
      (cylinderTangentialCoordinateDeriv_eq_spineCoordinateDeriv hQ m j hp).symm)).trans_le
        (h.trans_eq ?_)
    let D := b + (d : ℝ≥0) * b
    let c := linkSobolevSecondDerivativeRecoveryConstant A s * (b + (D + D))
    change ((c + c : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (K * B m)
    rw [← ENNReal.ofReal_coe_nnreal]
    apply congrArg ENNReal.ofReal
    simp only [c, D, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, hb, K]
    ring
  · intro m _
    exact le_of_eq (by dsimp only [B]; ring)

end Schauder.Analyticity
