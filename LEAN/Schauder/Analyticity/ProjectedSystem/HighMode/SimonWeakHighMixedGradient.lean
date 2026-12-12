import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationTrial
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonMixedBaseAngularHeightJets

/-! # The mixed tensor block is the angular gradient of the weighted base height derivative -/

namespace Schauder.Analyticity
open MeasureTheory
noncomputable section

variable {l d k n m : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {R : ℝ}

theorem SimonWeakTranslationTrial.mixedHessian_gradient_value
    (T : SimonWeakTranslationTrial A k n m R) (hm : 2 ≤ m) {p : Point n} (hp : p ∈ cylinder n R)
    (j : Fin (n+1)) (i : Fin A.count) :
    let g := (cylGradient T.height p - radialArrayCLM n _ (T.divided p)) j
    ∀ᵐ x ∂(volume : Measure (Vec l)), x ∈ A.integrationCell i → ∀ a : Fin 1 → Fin d,
      linkTensorValueComponent A (T.mixedHessian p j) i a x =
        linkJetComponent A g 1 (by omega) i a x := by
  intro g
  let J (a : Fin 1 → Fin d) := fun v : LinkSobolev A m => linkJetComponent A v 1 (by omega) i a
  let f := dirDeriv (coordDir n j) T.height p
  have gval : g = f - if j = 0 then T.divided p else 0 := by
    change (cylGradient T.height p - radialArrayCLM n _ (T.divided p)) j = _
    simp only [PiLp.sub_apply,radialArrayCLM_apply]
    rfl
  have hsub (a : Fin 1 → Fin d) : ∀ᵐ x ∂(volume : Measure (Vec l)), J a g x =
      J a f x - (if j = 0 then J a (T.divided p) x else 0) := by
    rw [gval]
    by_cases hj : j = 0
    · simp only [ite_eq_left hj]
      exact Lp.coeFn_sub (J a f) (J a (T.divided p))
    · simp only [ite_eq_right hj,sub_zero]
      exact Filter.Eventually.of_forall (fun _ => trivial)
  filter_upwards [T.blocks hm p hp i,ae_all_iff.mpr hsub] with x hx hy
  intro hcell a
  exact ((hx hcell).2.1 j a).trans (hy a).symm

end
end Schauder.Analyticity
