import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationNorms
import Schauder.LinkWeightedDerivatives
import Schauder.Geometry.Link.Sobolev.LinkSobolevRestrictionInjective

/-!
# Compatible normalized high-mode jets across localization patches
-/

namespace Schauder.Analyticity

open Set
open scoped ENNReal NNReal

variable {l d n s : ℕ} {Γ : Set (Vec d)}

private noncomputable def canonical_link_lift (A : LinkAtlas l Γ) {r t : ℕ} (h : r ≤ t)
    (u : LinkSobolev A r) : LinkSobolev A t := by
  classical
  exact if hLift : ∃ v : LinkSobolev A t, agrees_at_lower_order A h v u then
    hLift.choose else 0

private theorem canonical_link_lift_eq (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {r t : ℕ} (h : r ≤ t)
    {u : LinkSobolev A r} {v : LinkSobolev A t} (hv : agrees_at_lower_order A h v u) :
    canonical_link_lift A h u = v := by
  classical
  have hLift : ∃ w : LinkSobolev A t, agrees_at_lower_order A h w u := ⟨v, hv⟩
  unfold canonical_link_lift
  rw [dif_pos hLift]
  apply lowerLinkSobolevCLM_injective A hsphere h
  rw [(agrees_at_lower_order_iff A _ _ _).mp hLift.choose_spec, (agrees_at_lower_order_iff A _ _ _).mp hv]

/-- Local normalized Sobolev lifts agree wherever they describe the same
lower-order jets, even on portions of a patch outside the final cylinder. -/
theorem exists_compatible_normalized_high_lifts (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (q : Point n → LinkSobolev A s) :
    ∃ (Q : Point n → LinkSobolev A (s + 2))
      (G : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1))),
      ∀ (D : Set (Point n)) (Q' : Point n → LinkSobolev A (s + 2))
        (G' : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1))),
        (∀ p ∈ D, agrees_at_lower_order A (show s ≤ s + 2 by omega) (Q' p) (q p)) →
        (∀ p ∈ D, agrees_array_at_lower_order A (show s ≤ s + 1 by omega) (G' p) (rCylGradient q p)) →
        EqOn Q Q' D ∧ EqOn G G' D := by
  refine ⟨fun p => canonical_link_lift A (show s ≤ s + 2 by omega) (q p),
    fun p => WithLp.toLp 2 fun j => canonical_link_lift A (show s ≤ s + 1 by omega) (rCylGradient q p j),
    ?_⟩
  intro D Q' G' hQ' hG'
  refine ⟨fun p hp => canonical_link_lift_eq A hsphere _ (hQ' p hp), fun p hp => ?_⟩
  apply PiLp.ext
  intro j
  exact canonical_link_lift_eq A hsphere _ (hG' p hp j)

/-- The scaled Hölder norm only uses values on its physical patch. -/
theorem cylScaledHolderOn_congr {E : Type*} [NormedAddCommGroup E]
    (α : ℝ≥0) (ρ : ℝ) {D : Set (Point n)} {u v : Point n → E} (h : EqOn u v D) :
    cylScaledHolderOn α ρ D u = cylScaledHolderOn α ρ D v := by
  have he (p : D) : u p = v p := h p.property
  simp only [cylScaledHolderOn, cylSupOn, he]

end Schauder.Analyticity
