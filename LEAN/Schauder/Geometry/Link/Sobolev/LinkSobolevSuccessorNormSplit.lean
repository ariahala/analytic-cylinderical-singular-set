import Schauder.Geometry.Link.Sobolev.LinkSobolevRestriction

namespace Schauder

open scoped BigOperators

variable {l d s : ℕ} {Γ : Set (Vec d)}

/-- The norm squared is the lower-order norm squared plus the squared norms of the last-order components. -/
theorem norm_sq_linkSobolev_succ (A : LinkAtlas l Γ) (u : LinkSobolev A (s + 1)) :
    ‖u‖ ^ 2 =
      ‖lowerLinkSobolevCLM A (Nat.le_succ s) u‖ ^ 2 +
        ∑ i : Fin A.count, ∑ a : Fin (s + 1) → Fin d,
          ‖linkJetComponent A u (s + 1) (le_refl _) i a‖ ^ 2 := by
  classical
  have hnorm {t : ℕ} (v : LinkJetL2 A t) :
      ‖v‖ ^ 2 = ∑ x : LinkJetIndex A t, ‖v x‖ ^ 2 := by
    rw [PiLp.norm_eq_of_L2]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  change ‖u.val‖ ^ 2 =
    ‖(lowerLinkSobolevCLM A (Nat.le_succ s) u).val‖ ^ 2 +
      ∑ i : Fin A.count, ∑ a : Fin (s + 1) → Fin d,
        ‖linkJetComponent A u (s + 1) (le_refl _) i a‖ ^ 2
  rw [hnorm, lowerLinkSobolevCLM_val, hnorm, ← restrictLinkJetCLM_eq_lowerLinkJet]
  simp only [LinkJetIndex, Fintype.sum_sigma]
  rw [Fin.sum_univ_castSucc]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro b _
    exact congrArg (fun v => ‖v‖ ^ 2)
      (restrictLinkJetCLM_apply A (Nat.le_succ s) u.val ⟨j, b⟩).symm
  · exact Fintype.sum_prod_type _

end Schauder
