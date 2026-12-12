import Schauder.Geometry.Link.Spectral.LinkHighHilbertBasis
import Schauder.Geometry.Link.Sobolev.LinkSobolevRestriction

namespace Schauder

open scoped InnerProductSpace

/-- The Hilbert coordinates of a high Sobolev jet preserve its value norm. -/
theorem exists_linkHighValueCoefficientMap {l d k s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) {I : Set ℕ}
    (b : HilbertBasis I ℝ ↥(superlinearSubspace A k)) :
    let S : Submodule ℝ (LinkSobolev A s) :=
      (superlinearSubspace A k).comap
        ((restrictLinkJetCLM A (Nat.zero_le s)).toLinearMap.comp
          (linkSobolevSubspace A s).subtype)
    ∃ T : (↥S) →L[ℝ] lp (fun _ : I => ℝ) 2,
      (∀ u, ‖T u‖ = ‖lowerLinkJet A (Nat.zero_le s) u.val‖) ∧
      (∀ u i, T u i = ⟪(b i).val, lowerLinkJet A (Nat.zero_le s) u.val⟫_ℝ) := by
  intro S
  let R : S →L[ℝ] LinkJetL2 A 0 :=
    ((restrictLinkJetCLM A (Nat.zero_le s)).comp
      (linkSobolevSubspace A s).subtypeL).comp S.subtypeL
  let L : S →L[ℝ] ↥(superlinearSubspace A k) :=
    R.codRestrict (superlinearSubspace A k) fun u => u.property
  have hval (u : S) : (L u).val = lowerLinkJet A (Nat.zero_le s) u.val := by
    change restrictLinkJetCLM A (Nat.zero_le s) u.val.val = _
    exact restrictLinkJetCLM_eq_lowerLinkJet A (Nat.zero_le s) u.val
  refine ⟨b.repr.toLinearIsometry.toContinuousLinearMap.comp L, ?_, ?_⟩
  · intro u
    change ‖b.repr (L u)‖ = _
    rw [b.repr.norm_map]
    change ‖(L u).val‖ = _
    rw [hval u]
  · intro u i
    change b.repr (L u) i = _
    rw [HilbertBasis.repr_apply_apply]
    change ⟪(b i).val, (L u).val⟫_ℝ = _
    rw [hval u]

end Schauder
