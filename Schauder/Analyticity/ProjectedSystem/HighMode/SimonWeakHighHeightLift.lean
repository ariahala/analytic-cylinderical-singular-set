import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighPotentialValue
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighElliptic
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighRegHessian

/-! # Recovery of the two angular derivatives of the divided weak height -/

namespace Schauder.Analyticity
open MeasureTheory Module
noncomputable section

variable {l d m : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)

/-- The full angular lift of the divided height depends linearly and boundedly on
its original Sobolev value, the radial derivative and the angular Hessian block.
The chart Hessian equation, including its radial metric term, proves the lift. -/
theorem exists_weakHighDividedLift (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hm₂ : 2 ≤ m)
    (hm : finrank ℝ (Vec l) < 2*(m:ℝ)) :
    ∃ Q : (LinkSobolev A m × LinkSobolev A m × LinkTensorSobolev A 2 m) →L[ℝ] LinkSobolev A (m+2),
      ∀ {k n : ℕ} {R : ℝ} (T : SimonWeakTranslationTrial A k n m R) p, p ∈ cylinder n R →
        lowerLinkSobolevCLM A (Nat.le_add_right m 2)
          (Q (T.divided p,dirDeriv (radialDir n) T.height p,T.angularHessian p)) = T.divided p := by
  obtain ⟨P,hP⟩ := exists_weakJacobiPotential A hs hm
  obtain ⟨K,hK⟩ := exists_weakJacobiEllipticLift A hs m hm₂
  let E := LinkSobolev A m
  let Y := LinkTensorSobolev A 2 m
  let q := ContinuousLinearMap.fst ℝ E (E × Y)
  let tail := ContinuousLinearMap.snd ℝ E (E × Y)
  let dr := (ContinuousLinearMap.fst ℝ E Y).comp tail
  let H := (ContinuousLinearMap.snd ℝ E Y).comp tail
  let lap := (traceLinkTensorCLM A hs m).comp (H - (metricLinkTensorCLM A hs m).comp dr)
  refine ⟨K.comp (q.prod (-lap - P.comp q)),?_⟩
  intro k n R T p hp
  let Δ := traceLinkTensorCLM A hs m (T.angularHessian p - metricLinkTensorCLM A hs m (dirDeriv (radialDir n) T.height p))
  let h := T.divided p
  change lowerLinkSobolevCLM A _ (K (h,-Δ-P h)) = h
  apply hK
  intro i
  let J := fun u : E => linkJetComponent A u 0 (Nat.zero_le m) i Fin.elim0
  have he : J (-Δ - P h) = -J Δ - J (P h) := rfl
  filter_upwards [hP h i, traceLinkTensorCLM_hessianBlock A hs hm₂ T hp i,
    Lp.coeFn_sub (-J Δ) (J (P h)),Lp.coeFn_neg (J Δ)] with x hx hΔ hsub hneg
  intro hcell
  specialize hx hcell
  rw [linkJacobiPotentialChart_apply A i ⟨x,hcell.1⟩] at hx
  change J (-Δ - P h) x = -_ - _ - (0:ℝ) • _
  rw [he,hsub]
  simp only [Pi.sub_apply,hneg,Pi.neg_apply,zero_smul,sub_zero]
  exact congrArg₂ (fun a b : Vec d => -a-b) (hΔ hcell) hx

end
end Schauder.Analyticity
