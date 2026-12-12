import Schauder.Analyticity.SpineLocalization.NearSpine.TangentialLocalizationAnchorBounds
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionHighRemainder
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuotDegreeOne
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuotOperators
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuotTranslation
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationLowRemainder
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationWeakRemainder
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyDegreeOne

/-!
# The linear block system for the localization remainder
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ContDiff

variable {l d n s : ℕ} {Γ : Set (Vec d)}

/-- The pointwise and weak equations of the minimal linear block system on
a cylinder, with the classical admissibility of Proposition 2.10. -/
structure MinimalLinearSystemOn (A : LinkAtlas l Γ) (k : ℕ) (R : ℝ)
    (zH fH : Point n → LinkSobolev A s) (z₀ f₀ : Point n → Vec d)
    (z₁ f₁ : Point n → ↥(linkDegreeOneSubspace A k)) : Prop where
  high : ∀ p ∈ cylinder n R, is_high_link_section A k (zH p) ∧ is_high_link_section A k (fH p)
  highSmooth : ContDiffOn ℝ 2 (fun p => p.1⁻¹ • zH p) (cylinder n R)
  highBound : cylSup R (fun p => p.1⁻¹ • zH p) < ⊤
  translationSmooth : ContDiffOn ℝ 2 z₀ (cylinder n R)
  translationBound : cylSup R z₀ < ⊤
  degreeOneSmooth : ContDiffOn ℝ 2 z₁ (cylinder n R)
  degreeOneBound : cylSup R z₁ < ⊤
  highEquation : ∀ p ∈ cylinder n R, ∃ u : LinkSobolev A (s + 2),
    agrees_at_lower_order A (show s ≤ s + 2 by omega) u (p.1⁻¹ • zH p) ∧
      has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) u (p.1 • translationOp k zH p - fH p)
  translationEquation : ∀ p ∈ cylinder n R, translationOp k z₀ p = p.1⁻¹ • f₀ p
  degreeOneEquation : ∀ p ∈ cylinder n R, degreeOneOp k z₁ p = (p.1 ^ 2)⁻¹ • f₁ p
  translationWeak : translation_weak_on k R z₀ f₀
  degreeOneWeak : degree_one_weak_on k R z₁ f₁

theorem contDiffOn_height_of_normalized {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {u : Point n → E}
    (h : ContDiffOn ℝ 2 (fun p => p.1⁻¹ • u p) (cylinder n R)) :
    ContDiffOn ℝ 2 u (cylinder n R) := by
  refine (contDiff_fst.contDiffOn.smul h).congr fun p hp => ?_
  change u p = p.1 • (p.1⁻¹ • u p)
  rw [smul_smul, mul_inv_cancel₀ hp.1.1.ne', one_smul]

private theorem continuousOn_tangentialDiffQuot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (v : Vec n) {R S : ℝ} (hfit : ‖t • v‖ + R ≤ S)
    {u : Point n → E} (hu : ContinuousOn u (cylinder n S)) :
    ContinuousOn (tangentialDiffQuot t v u) (cylinder n R) :=
  contDiffOn_zero.mp (contDiffOn_tangentialDiffQuot t v hfit (contDiffOn_zero.mpr hu))

private theorem smooth_and_bounded_convolve_remainder {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℓ R S : ℝ} (hℓ : 0 ≤ ℓ) (hfit : ℓ + R ≤ S) (K : Vec n → ℝ)
    (hK : ContDiff ℝ 2 K) (hP : ∀ a ∈ Metric.closedBall 0 ℓ, 0 ≤ K a)
    (hMass : (∫ a in Metric.closedBall 0 ℓ, K a) = 1)
    {u : Point n → E} (hu : ContDiffOn ℝ 2 u (cylinder n S)) (hB : cylSup S u < ⊤) :
    ContDiffOn ℝ 2 (u - tangentialConvolve ℓ K u) (cylinder n R) ∧
      cylSup R (u - tangentialConvolve ℓ K u) < ⊤ := by
  have hRS : R ≤ S := (le_add_of_nonneg_left hℓ).trans hfit
  have hSub : cylinder n R ⊆ cylinder n S :=
    prod_mono (Ioo_subset_Ioo le_rfl hRS) (Metric.ball_subset_ball hRS)
  have hC := cylSup_tangentialConvolve_le K hK.continuous hP hMass hfit hu.continuousOn hB
  refine ⟨(hu.mono hSub).sub (contDiffOn_tangentialConvolve ℓ K hK hfit hu), ?_⟩
  refine lt_of_le_of_lt ?_ (show ENNReal.ofReal (2 * (cylSup S u).toReal) < ⊤ from ENNReal.ofReal_lt_top)
  refine iSup_le fun p => ENNReal.ofReal_le_ofReal ?_
  have huP := norm_le_toReal_cylSup hB (hSub p.property)
  have hcP := (norm_le_toReal_cylSup (hC.trans_lt hB) p.property).trans (ENNReal.toReal_mono hB.ne hC)
  exact (norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add huP hcP)

/-- The signed difference quotient preserves the entire classical block
system and both weak identities after restricting to the overlap. -/
theorem MinimalLinearSystemOn.tangentialDiffQuot (A : LinkAtlas l Γ) (k : ℕ) (hk : 2 ≤ k)
    {R S t : ℝ} (ht : t ≠ 0) (v : Vec n) (hfit : ‖t • v‖ + R ≤ S)
    {zH fH : Point n → LinkSobolev A s} {z₀ f₀ : Point n → Vec d}
    {z₁ f₁ : Point n → ↥(linkDegreeOneSubspace A k)}
    (h : MinimalLinearSystemOn A k S zH fH z₀ f₀ z₁ f₁)
    (hf₀ : ContinuousOn f₀ (cylinder n S)) (hf₀B : cylSup S f₀ < ⊤)
    (hf₁ : ContinuousOn f₁ (cylinder n S)) (hf₁B : cylSup S f₁ < ⊤) :
    MinimalLinearSystemOn A k R (tangentialDiffQuot t v zH) (tangentialDiffQuot t v fH)
      (tangentialDiffQuot t v z₀) (tangentialDiffQuot t v f₀)
      (tangentialDiffQuot t v z₁) (tangentialDiffQuot t v f₁) := by
  have hqEq : (fun p : Point n => p.1⁻¹ • Analyticity.tangentialDiffQuot t v zH p) =
      Analyticity.tangentialDiffQuot t v (fun p => p.1⁻¹ • zH p) :=
    (funext (tangentialDiffQuot_radial_smul t v Inv.inv zH)).symm
  refine ⟨fun p hp => ⟨?_, ?_⟩, ?_, ?_,
    contDiffOn_tangentialDiffQuot t v hfit h.translationSmooth,
    cylSup_tangentialDiffQuot_lt_top t v hfit h.translationBound,
    contDiffOn_tangentialDiffQuot t v hfit h.degreeOneSmooth,
    cylSup_tangentialDiffQuot_lt_top t v hfit h.degreeOneBound,
    high_jacobi_equation_tangentialDiffQuot A k v hfit zH fH h.highSmooth h.highEquation,
    translationOp_tangentialDiffQuot_eq_source k t v hfit h.translationSmooth h.translationEquation,
    degreeOneOp_tangentialDiffQuot_eq_source k t v hfit h.degreeOneSmooth h.degreeOneEquation,
    translation_weak_on_tangentialDiffQuot k hk ht v hfit h.translationWeak
      h.translationSmooth.continuousOn hf₀ h.translationBound hf₀B,
    degree_one_weak_on_tangentialDiffQuot k (by omega) t ht v hfit h.degreeOneWeak
      h.degreeOneSmooth.continuousOn hf₁ h.degreeOneBound hf₁B⟩
  · exact is_high_link_section_tangentialDiffQuot A k v hfit (fun x hx => (h.high x hx).1) p hp
  · exact is_high_link_section_tangentialDiffQuot A k v hfit (fun x hx => (h.high x hx).2) p hp
  · rw [hqEq]
    exact contDiffOn_tangentialDiffQuot t v hfit h.highSmooth
  · rw [hqEq]
    exact cylSup_tangentialDiffQuot_lt_top t v hfit h.highBound

/-- Subtracting a normalized tangential average from both sides preserves
admissibility and the exact equations on the cylinder where the kernel fits. -/
theorem MinimalLinearSystemOn.convolve_remainder (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (hk : 2 ≤ k)
    {ℓ R S : ℝ} (hℓ : 0 ≤ ℓ) (K : Vec n → ℝ) (hK : ContDiff ℝ 2 K)
    (hP : ∀ a ∈ Metric.closedBall 0 ℓ, 0 ≤ K a) (hMass : (∫ a in Metric.closedBall 0 ℓ, K a) = 1)
    (hfit : ℓ + R ≤ S)
    {zH fH : Point n → LinkSobolev A s} {z₀ f₀ : Point n → Vec d}
    {z₁ f₁ : Point n → ↥(linkDegreeOneSubspace A k)}
    (h : MinimalLinearSystemOn A k S zH fH z₀ f₀ z₁ f₁)
    (hfH : ContinuousOn fH (cylinder n S))
    (hf₀ : ContinuousOn f₀ (cylinder n S)) (hf₀B : cylSup S f₀ < ⊤)
    (hf₁ : ContinuousOn f₁ (cylinder n S)) (hf₁B : cylSup S f₁ < ⊤) :
    let e := fun {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : Point n → E) =>
      u - tangentialConvolve ℓ K u
    MinimalLinearSystemOn A k R (e zH) (e fH) (e z₀) (e f₀) (e z₁) (e f₁) := by
  dsimp only
  have hqEq : (fun p : Point n => p.1⁻¹ • (zH - tangentialConvolve ℓ K zH) p) =
      (fun p : Point n => p.1⁻¹ • zH p) - tangentialConvolve ℓ K (fun p => p.1⁻¹ • zH p) := by
    funext p
    simp only [Pi.sub_apply, tangentialConvolve_radial_smul ℓ K Inv.inv zH p, smul_sub]
  obtain ⟨hq, hqB⟩ := smooth_and_bounded_convolve_remainder hℓ hfit K hK hP hMass h.highSmooth h.highBound
  obtain ⟨hz₀, hz₀B⟩ := smooth_and_bounded_convolve_remainder hℓ hfit K hK hP hMass h.translationSmooth h.translationBound
  obtain ⟨hz₁, hz₁B⟩ := smooth_and_bounded_convolve_remainder hℓ hfit K hK hP hMass h.degreeOneSmooth h.degreeOneBound
  refine ⟨fun p hp => ⟨?_, ?_⟩, hqEq.symm ▸ hq, hqEq.symm ▸ hqB, hz₀, hz₀B, hz₁, hz₁B,
    high_jacobi_equation_tangentialRemainder A hsphere k ℓ hℓ K hK hfit zH fH h.highSmooth hfH h.highEquation,
    fun p hp => translationOp_tangentialConvolve_remainder k hℓ hfit K hK h.translationSmooth h.translationEquation hp,
    fun p hp => degreeOneOp_tangentialConvolve_remainder k hℓ hfit K hK h.degreeOneSmooth h.degreeOneEquation hp,
    translation_weak_on_tangentialRemainder k hk hℓ K hK.continuous hP hMass hfit h.translationWeak
      h.translationSmooth.continuousOn hf₀ h.translationBound hf₀B,
    degree_one_weak_on_tangentialRemainder k (by omega) hℓ K hK.continuous hP hMass hfit h.degreeOneWeak
      h.degreeOneSmooth.continuousOn hf₁ h.degreeOneBound hf₁B⟩
  · exact is_high_link_section_tangentialRemainder A k ℓ hℓ K hK.continuous hfit
      (contDiffOn_height_of_normalized h.highSmooth).continuousOn (fun x hx => (h.high x hx).1) p hp
  · exact is_high_link_section_tangentialRemainder A k ℓ hℓ K hK.continuous hfit hfH
      (fun x hx => (h.high x hx).2) p hp

end Schauder.Analyticity
