import Schauder.Geometry.Link.Sobolev.LinkSobolevRestrictionInjective
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Extending bounded angular Sobolev lifts from a dense set -/

namespace Schauder

noncomputable section

variable {l d s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {X E : Type*} [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded lift to angular Sobolev order (s) on a dense linear set
extends to the whole carrier and retains its exact order-zero representative. -/
theorem exists_linkSobolevLift_of_dense (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (J : X →ₗ[ℝ] E) (hJ : DenseRange J) (L : E →L[ℝ] LinkJetL2 A 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hLift : ∀ x, ∃ u : LinkSobolev A s,
      lowerLinkJet A (Nat.zero_le s) u = L (J x) ∧ ‖u‖ ≤ C * ‖J x‖) :
    ∃ T : E →L[ℝ] LinkSobolev A s, ‖T‖ ≤ C ∧
      ∀ z, lowerLinkJet A (Nat.zero_le s) (T z) = L z := by
  let lower : LinkSobolev A s →L[ℝ] LinkJetL2 A 0 :=
    (linkSobolevSubspace A 0).subtypeL.comp (lowerLinkSobolevCLM A (Nat.zero_le s))
  have hlower (u : LinkSobolev A s) : lower u = lowerLinkJet A (Nat.zero_le s) u :=
    lowerLinkSobolevCLM_val A (Nat.zero_le s) u
  have hinj : Function.Injective lower := by
    intro u v huv
    exact lowerLinkSobolevCLM_injective A hs (Nat.zero_le s) (Subtype.ext huv)
  let _ : CompleteSpace (LinkSobolev A s) :=
    (isClosed_closure : IsClosed (linkSobolevSubspace A s : Set (LinkJetL2 A s))).completeSpace_coe
  choose u hu hnorm using hLift
  have huv (x : X) : lower (u x) = L (J x) := (hlower _).trans (hu x)
  let U : X →ₗ[ℝ] LinkSobolev A s :=
    { toFun := u
      map_add' := fun x y => hinj (by simp only [huv, map_add])
      map_smul' := fun a x => hinj (by simp only [huv, map_smul, RingHom.id_apply]) }
  let T := U.extendOfNorm J
  refine ⟨T, LinearMap.opNorm_extendOfNorm_le hJ hC hnorm, fun z => (hlower _).symm.trans ?_⟩
  refine hJ.induction_on z (isClosed_eq (lower.continuous.comp T.continuous) L.continuous) ?_
  intro x
  change lower (T (J x)) = L (J x)
  rw [LinearMap.extendOfNorm_eq hJ ⟨C, hnorm⟩]
  exact huv x

end
end Schauder
