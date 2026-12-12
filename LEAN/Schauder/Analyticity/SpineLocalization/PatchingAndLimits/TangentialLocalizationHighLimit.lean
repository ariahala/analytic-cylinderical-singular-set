import Schauder.Geometry.Link.Sobolev.LinkSobolevRestriction
import Schauder.MinimalFixedEstimate

/-! Closedness of the order-zero high-mode constraint in angular Sobolev spaces. -/

namespace Schauder.Analyticity

open Filter
open scoped Topology

variable {l d s : ℕ} {Γ : Set (Vec d)}

/-- The high-mode constraint is the kernel of projection onto the low angular modes
after restriction to order zero. -/
theorem isClosed_setOf_is_high_link_section (A : LinkAtlas l Γ) (k : ℕ) :
    IsClosed {z : LinkSobolev A s | is_high_link_section A k z} := by
  let low := (Submodule.span ℝ
    (linkTranslationJets A ∪ linkEigenJets A ((k : ℝ) - 1))).topologicalClosure
  let : CompleteSpace low :=
    (isClosed_closure : IsClosed (low : Set (LinkJetL2 A 0))).completeSpace_coe
  let L : LinkSobolev A s →L[ℝ] LinkJetL2 A 0 := low.starProjection.comp
    ((linkSobolevSubspace A 0).subtypeL.comp (lowerLinkSobolevCLM A (Nat.zero_le s)))
  have hL : {z : LinkSobolev A s | is_high_link_section A k z} = {z | L z = 0} := by
    ext z
    change is_high_link_section A k z ↔ low.starProjection (lowerLinkSobolevCLM A (Nat.zero_le s) z).val = 0
    rw [lowerLinkSobolevCLM_val]
    change lowerLinkJet A (Nat.zero_le s) z - low.starProjection (lowerLinkJet A (Nat.zero_le s) z) =
      lowerLinkJet A (Nat.zero_le s) z ↔ low.starProjection (lowerLinkJet A (Nat.zero_le s) z) = 0
    exact sub_eq_self
  rw [hL]
  exact isClosed_eq L.continuous continuous_const

/-- Sobolev limits preserve the order-zero high-mode constraint. -/
theorem is_high_link_section_of_tendsto (A : LinkAtlas l Γ) (k : ℕ)
    {ι : Type*} {b : Filter ι} [NeBot b] {u : ι → LinkSobolev A s} {z : LinkSobolev A s}
    (hu : Tendsto u b (𝓝 z)) (h : ∀ᶠ i in b, is_high_link_section A k (u i)) :
    is_high_link_section A k z :=
  (isClosed_setOf_is_high_link_section A k).mem_of_tendsto hu h

end Schauder.Analyticity
