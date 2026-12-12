import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighHeightLift
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighSource

/-! # The angular Jacobi graph for the stationary weak high equation -/

namespace Schauder.Analyticity

open Module Set

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ] {R : ℝ}

open private has_jacobi_value_zero_smul from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuotHigh

/-- Vanishing of the tested physical Euler balance identifies the signed high
source in the full angular Sobolev graph of the fixed-domain estimate. The
angular Hessian block supplies the two additional derivatives of the divided
height used on the input side of that graph. -/
theorem SimonWeakTranslationTrial.exists_highJacobiLift_of_stationary
    (T : SimonWeakTranslationTrial A k n s R) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (D : AnnularChartCover A) (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (hk : k = l + 1) (hm : (finrank ℝ (Vec l) : ℝ) / 2 + 2 < (s : ℝ))
    (hs₂ : 2 ≤ s) (hmin : is_minimal_spherical_link A) {p : Point n}
    (hp : p ∈ cylinder n R) {Q : LinkSobolev A s}
    (hQ : T.IsPhysicalHighSource hs D v hk hm p (lowerLinkJet A (Nat.zero_le s) Q))
    (hstationary : ∀ η : SmoothNormalSection A,
      is_high_link_section A k (smoothLinkSobolev A hs 0 η) →
        T.highEulerTested hs D v hk hm p η = 0) :
    ∃ u : LinkSobolev A (s + 2),
      agrees_at_lower_order A (Nat.le_add_right s 2) u (T.divided p) ∧
      has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) u
        (p.1 • translationOp k T.height p - Q) := by
  obtain ⟨lift, hlift⟩ :=
    exists_weakHighDividedLift A hs hs₂ (by linarith : finrank ℝ (Vec l) < 2 * (s : ℝ))
  let u := lift (T.divided p, dirDeriv (radialDir n) T.height p, T.angularHessian p)
  have hu : lowerLinkSobolevCLM A (Nat.le_add_right s 2) u = T.divided p := hlift T p hp
  refine ⟨u, (agrees_at_lower_order_iff A _ _ _).mpr hu, ?_⟩
  let L₂ := lowerLinkSobolevCLM A hs₂
  let L₀ := lowerLinkSobolevCLM A (Nat.zero_le s)
  let J := simonWeakNegativeJacobi A hs hs₂
  have hmodel : (L₀ Q).val =
      p.1 • ((L₀ (translationOp k T.height p)).val - (p.1 ^ 2)⁻¹ • (J (T.height p)).val) :=
    hQ.eq_scaledJacobi_of_stationary hs D v hk T hm hp hs₂ hmin hstationary
  have hout : L₀ (p.1 • translationOp k T.height p - Q) = p.1⁻¹ • J (T.height p) := by
    apply Subtype.ext
    rw [map_sub, map_smul]
    change p.1 • (L₀ (translationOp k T.height p)).val - (L₀ Q).val =
      p.1⁻¹ • (J (T.height p)).val
    have hr : p.1 * (p.1 ^ 2)⁻¹ = p.1⁻¹ := by
      rw [pow_two, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hp.1.1.ne', one_mul]
    rw [hmodel, smul_sub, sub_sub_cancel, smul_smul, hr]
  have hin : lowerLinkSobolevCLM A (show 2 ≤ s + 2 by omega) u = p.1⁻¹ • L₂ (T.height p) := by
    apply Subtype.ext
    have he := congrArg (fun z => (L₂ z).val) hu
    rw [show (p.1⁻¹ • L₂ (T.height p) : LinkSobolev A 2) = L₂ (T.divided p) from
      (L₂.map_smul p.1⁻¹ (T.height p)).symm]
    simpa only [L₂, lowerLinkSobolevCLM_val, lowerLinkJet_lowerLinkSobolevCLM] using he
  have hJ : has_jacobi_value A 0 (le_refl 2) (L₂ (T.height p)) (J (T.height p)) :=
    (exists_unshifted_linkJacobiCLM A hs 0).choose_spec.choose_spec.2.1 _
  rw [has_jacobi_value_iff_lower_orders, ← show L₀ = lowerLinkSobolevCLM A (Nat.zero_le s) from rfl,
    hout, hin]
  exact has_jacobi_value_zero_smul A (le_refl 2) p.1⁻¹ hJ

end Schauder.Analyticity
