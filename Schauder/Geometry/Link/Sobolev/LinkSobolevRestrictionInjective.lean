import Schauder.Geometry.Link.Sobolev.LinkSobolevSuccessorRestrictionInjective
import Schauder.Geometry.Link.Sobolev.LinkSobolevLowerOrderTrans

namespace Schauder

/-- On a spherical link, a completed Sobolev section is determined by its jets
through any lower order, including the value jet alone. -/
theorem lowerLinkSobolevCLM_injective {l d r s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (h : r ≤ s) :
    Function.Injective (lowerLinkSobolevCLM A h) := by
  refine Nat.le_induction ?_ (fun t hrt ih => ?_) s h
  · have hid (u : LinkSobolev A r) : lowerLinkSobolevCLM A le_rfl u = u := by
      apply Subtype.ext
      rw [lowerLinkSobolevCLM_val]
      ext1 j
      rcases j with ⟨⟨j, hj⟩, i, a⟩
      rfl
    intro u v huv
    rwa [hid, hid] at huv
  · have hcomp (u : LinkSobolev A (t + 1)) :
        lowerLinkSobolevCLM A hrt (lowerLinkSobolevCLM A (Nat.le_succ t) u) =
          lowerLinkSobolevCLM A (hrt.trans (Nat.le_succ t)) u := by
      apply Subtype.ext
      rw [lowerLinkSobolevCLM_val, lowerLinkSobolevCLM_val]
      exact lowerLinkJet_lowerLinkSobolevCLM A hrt (Nat.le_succ t) u
    intro u v huv
    apply lowerLinkSobolevCLM_succ_injective A hsphere
    apply ih
    rwa [hcomp, hcomp]

end Schauder
