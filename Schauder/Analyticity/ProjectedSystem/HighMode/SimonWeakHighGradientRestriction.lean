import Schauder.Estimates.FixedDomain.Minimal.Tensor.LinkTensorDerivative

/-! # Restrictions of completed angular tensor jets -/

namespace Schauder.Analyticity

open MeasureTheory

noncomputable section

variable {l d b r s : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)

private def lowerTensorIndex (h : r ≤ s) (t : LinkTensorJetIndex A b r) : LinkTensorJetIndex A b s :=
  ⟨⟨t.1.val, Nat.lt_of_lt_of_le t.1.isLt (Nat.succ_le_succ h)⟩,t.2⟩

private def lowerTensorJetCLM (b : ℕ) (h : r ≤ s) : LinkTensorJetL2 A b s →L[ℝ] LinkTensorJetL2 A b r :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun t => PiLp.proj 2 _ (lowerTensorIndex A h t))

private theorem lowerTensorJetCLM_mem (h : r ≤ s) (z : LinkTensorSobolev A b s) :
    lowerTensorJetCLM A b h z.val ∈ linkTensorSobolevSubspace A b r := by
  let L := lowerTensorJetCLM A b h
  let V := linkTensorSobolevSubspace A b r
  apply Submodule.topologicalClosure_minimal (t := V.comap L.toLinearMap) _ _
    (isClosed_closure.preimage L.continuous) z.property
  apply Submodule.span_le.mpr
  rintro u ⟨T,hT,hu⟩
  apply Submodule.le_topologicalClosure _
  exact Submodule.subset_span ⟨T,hT,fun t => hu (lowerTensorIndex A h t)⟩

/-- Discard the high derivative rows of a completed covariant tensor. -/
def lowerLinkTensorSobolevCLM (b : ℕ) (h : r ≤ s) :
    LinkTensorSobolev A b s →L[ℝ] LinkTensorSobolev A b r :=
  ((lowerTensorJetCLM A b h).comp (linkTensorSobolevSubspace A b s).subtypeL).codRestrict
    (linkTensorSobolevSubspace A b r) (lowerTensorJetCLM_mem A h)

@[simp] theorem linkTensorValueComponent_lowerLinkTensorSobolevCLM (h : r ≤ s)
    (z : LinkTensorSobolev A b s) (i : Fin A.count) (a : Fin b → Fin d) :
    linkTensorValueComponent A (lowerLinkTensorSobolevCLM A b h z) i a =
      linkTensorValueComponent A z i a := rfl

theorem lowerLinkTensorSobolevCLM_apply (h : r ≤ s) (z : LinkTensorSobolev A b s)
    (j : Fin (r+1)) (i : Fin A.count) (a : Fin (b+j.val) → Fin d) :
    (lowerLinkTensorSobolevCLM A b h z).val ⟨j,i,a⟩ =
      z.val ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ h)⟩,i,a⟩ := rfl

end
end Schauder.Analyticity
