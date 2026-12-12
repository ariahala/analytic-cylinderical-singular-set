import Schauder.Geometry.Link.Sobolev.LinkSobolevLowerOrderTrans

namespace Schauder

/-- Forgetting higher derivatives does not change the angular mode condition. -/
theorem is_superlinear_section_lowerLinkSobolevCLM_iff
    {l d r s : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (k : ℕ)
    (h : r ≤ s) (u : LinkSobolev A s) :
    is_superlinear_section A k (lowerLinkSobolevCLM A h u) ↔
      is_superlinear_section A k u := by
  unfold is_superlinear_section
  rw [lowerLinkJet_lowerLinkSobolevCLM A (Nat.zero_le r) h u]

end Schauder
