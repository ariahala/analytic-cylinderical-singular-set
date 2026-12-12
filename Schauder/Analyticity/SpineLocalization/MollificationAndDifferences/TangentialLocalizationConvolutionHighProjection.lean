import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolution
import Schauder.Geometry.Link.Sobolev.LinkSobolevRestriction
import Schauder.MinimalFixedEstimate

/-!
# High-mode projection of tangential averages
-/

namespace Schauder.Analyticity

open MeasureTheory

/-- Tangential convolution preserves the order-zero high-mode condition on
the cylinder where the entire kernel slice stays in the data cylinder. -/
theorem is_high_link_section_tangentialConvolve
    {l d n s : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (k : ℕ)
    (ℓ : ℝ) (K : Vec n → ℝ) (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S)
    {u : Point n → LinkSobolev A s} (hu : ContinuousOn u (cylinder n S))
    (hhigh : ∀ p ∈ cylinder n S, is_high_link_section A k (u p)) :
    ∀ p ∈ cylinder n R, is_high_link_section A k (tangentialConvolve ℓ K u p) := by
  intro p hp
  let low := (Submodule.span ℝ
    (linkTranslationJets A ∪ linkEigenJets A ((k : ℝ) - 1))).topologicalClosure
  let : CompleteSpace low :=
    (isClosed_closure : IsClosed (low : Set (LinkJetL2 A 0))).completeSpace_coe
  let : CompleteSpace (LinkSobolev A s) :=
    (isClosed_closure : IsClosed (linkSobolevSubspace A s : Set (LinkJetL2 A s))).completeSpace_coe
  let L : LinkSobolev A s →L[ℝ] LinkJetL2 A 0 := low.starProjection.comp
    ((linkSobolevSubspace A 0).subtypeL.comp (lowerLinkSobolevCLM A (Nat.zero_le s)))
  have hL (z : LinkSobolev A s) : L z = 0 ↔ is_high_link_section A k z := by
    change low.starProjection (lowerLinkSobolevCLM A (Nat.zero_le s) z).val = 0 ↔ _
    rw [lowerLinkSobolevCLM_val]
    change low.starProjection (lowerLinkJet A (Nat.zero_le s) z) = 0 ↔
      lowerLinkJet A (Nat.zero_le s) z - low.starProjection (lowerLinkJet A (Nat.zero_le s) z) =
        lowerLinkJet A (Nat.zero_le s) z
    exact sub_eq_self.symm
  apply (hL _).mp
  let D := Metric.closedBall (0 : Vec n) ℓ
  have hI : IntegrableOn (fun a => K a • u (spineRescale a 1 p)) D :=
    integrableOn_tangentialConvolve_integrand ℓ K hK hfit hu hp
  change L (∫ a in D, K a • u (spineRescale a 1 p)) = 0
  rw [← L.integral_comp_comm hI]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro a ha
  have ha' : ‖a‖ ≤ ℓ := by
    simpa only [D, Metric.mem_closedBall, dist_zero_right] using ha
  have hfit' : ‖a‖ + 1 * R ≤ S := by
    rw [one_mul]
    exact (add_le_add ha' (le_refl R)).trans hfit
  have hmem : spineRescale a 1 p ∈ cylinder n S :=
    mapsTo_spineRescale_cylinder a zero_lt_one hfit' hp
  change L (K a • u (spineRescale a 1 p)) = 0
  rw [map_smul, (hL _).mpr (hhigh _ hmem), smul_zero]

end Schauder.Analyticity
