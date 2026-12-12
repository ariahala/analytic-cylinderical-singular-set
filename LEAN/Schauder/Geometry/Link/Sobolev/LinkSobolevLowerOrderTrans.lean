import Schauder.Geometry.Link.Sobolev.LinkSobolevRestriction

namespace Schauder

variable {l d r s t : ℕ} {Γ : Set (Vec d)}

/-- Lowering a completed link jet in two steps retains the same components
as lowering it directly. -/
theorem lowerLinkJet_lowerLinkSobolevCLM (A : LinkAtlas l Γ)
    (hrs : r ≤ s) (hst : s ≤ t) (u : LinkSobolev A t) :
    lowerLinkJet A hrs (lowerLinkSobolevCLM A hst u) =
      lowerLinkJet A (hrs.trans hst) u := by
  ext1 t
  simp only [lowerLinkJet, linkJetComponent, lowerLinkSobolevCLM_val]

end Schauder
