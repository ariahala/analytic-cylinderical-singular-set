import Schauder.Geometry.Link.Sobolev.LinkSobolevRestriction
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

namespace Schauder

variable {l d k s : ℕ} {Γ : Set (Vec d)}

theorem isClosed_setOf_is_superlinear_section (A : LinkAtlas l Γ) :
    IsClosed {u : LinkSobolev A s | is_superlinear_section A k u} := by
  let lower := lowerLinkSobolevCLM A (Nat.zero_le s)
  have hclosed : IsClosed (superlinearSubspace A k : Set (LinkJetL2 A 0)) :=
    isClosed_closure
  have hcont : Continuous (fun u : LinkSobolev A s => (lower u).val) :=
    continuous_subtype_val.comp lower.continuous
  have hset :
      {u : LinkSobolev A s | is_superlinear_section A k u} =
        (fun u : LinkSobolev A s => (lower u).val) ⁻¹'
          (superlinearSubspace A k : Set (LinkJetL2 A 0)) := by
    ext u
    change is_superlinear_section A k u ↔ (lower u).val ∈ superlinearSubspace A k
    rw [is_superlinear_section_iff u, ← lowerLinkSobolevCLM_val A (Nat.zero_le s) u]
  rw [hset]
  exact hclosed.preimage hcont

end Schauder
