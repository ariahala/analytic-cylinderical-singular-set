import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceSobolevProjection
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighSource

/-! # The physical high, translation and degree-one source range -/

namespace Schauder.Analyticity
open Set
noncomputable section

variable {l d k s : ℕ} {Γ : Set (Vec d)}

/-- The geometric high Sobolev block, using physical order-zero
orthogonality to translations and degree-one Jacobi fields. -/
def simonPhysicalHighSobolevSpace (A : LinkAtlas l Γ) (k s : ℕ) : Submodule ℝ (LinkSobolev A s) :=
  (simonModelLowSpace A k)ᗮ.comap
    (((linkSobolevSubspace A 0).subtypeL.comp (lowerLinkSobolevCLM A (Nat.zero_le s))).toLinearMap)

theorem mem_simonPhysicalHighSobolevSpace_iff (A : LinkAtlas l Γ) (u : LinkSobolev A s) :
    u ∈ simonPhysicalHighSobolevSpace A k s ↔ is_high_link_section A k u := by
  change (lowerLinkSobolevCLM A (Nat.zero_le s) u).val ∈ (simonModelLowSpace A k)ᗮ ↔ _
  rw [lowerLinkSobolevCLM_val]
  exact (simonModel_high_iff_orthogonal A _).symm

theorem isClosed_simonPhysicalHighSobolevSpace (A : LinkAtlas l Γ) (k s : ℕ) :
    IsClosed (simonPhysicalHighSobolevSpace A k s : Set (LinkSobolev A s)) :=
  (simonModelLowSpace A k).isClosed_orthogonal.preimage
    (((linkSobolevSubspace A 0).subtypeL.comp (lowerLinkSobolevCLM A (Nat.zero_le s))).continuous)

instance (A : LinkAtlas l Γ) (k s : ℕ) : CompleteSpace ↥(simonPhysicalHighSobolevSpace A k s) := by
  let : CompleteSpace (LinkSobolev A s) := isClosed_closure.completeSpace_coe
  exact (isClosed_simonPhysicalHighSobolevSpace A k s).completeSpace_coe

/-- Target of the joint projected nonlinearity, before taking Hölder fields. -/
abbrev SimonMixedSourceRange (A : LinkAtlas l Γ) (k s : ℕ) :=
  ↥(simonPhysicalHighSobolevSpace A k s) × Vec d × ↥(linkDegreeOneSubspace A k)

end
end Schauder.Analyticity
