import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelTranslationHessian

/-! # Normalizing the translation balance by the link Gram operator -/

namespace Schauder.Analyticity
open scoped InnerProductSpace

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)

/-- The link Gram form separates translation vectors under the isolated-vertex
hypothesis. -/
theorem eq_of_simonTranslationGramPairings (hl : 0 < l) (hcone : is_minimal_cone_link A)
    {x y : Vec d}
    (hpair : ∀ w : Vec d, ⟪simonTranslationGramOperator A hs x, w⟫_ℝ =
      ⟪simonTranslationGramOperator A hs y, w⟫_ℝ) : x = y := by
  by_contra hne
  have hp := simonTranslationGramOperator_pos A hs hl hcone (sub_ne_zero.mpr hne)
  rw [map_sub, inner_sub_left, hpair (x - y), sub_self] at hp
  exact (lt_irrefl _ hp)

/-- The positive translation Gram operator and its bounded inverse, on the
finite-dimensional translation space. -/
def simonTranslationGramEquiv (hl : 0 < l) (hcone : is_minimal_cone_link A) :
    Vec d ≃L[ℝ] Vec d :=
  (LinearEquiv.ofInjectiveEndo (simonTranslationGramOperator A hs).toLinearMap
    (fun _ _ h => eq_of_simonTranslationGramPairings A hs hl hcone
      fun w => congrArg (fun a => ⟪a,w⟫_ℝ) h)).toContinuousLinearEquiv

@[simp] theorem simonTranslationGramEquiv_apply (hl : 0 < l) (hcone : is_minimal_cone_link A)
    (x : Vec d) : simonTranslationGramEquiv A hs hl hcone x = simonTranslationGramOperator A hs x := rfl

/-- Applying the inverse link Gram metric to a vector-valued translation
balance cancels the Gram factor in its derivative. -/
theorem hasDerivAt_simonTranslationGram_normalize (hl : 0 < l) (hcone : is_minimal_cone_link A)
    {F : ℝ → Vec d} {L : Vec d} {t : ℝ}
    (hF : HasDerivAt F (simonTranslationGramOperator A hs L) t) :
    HasDerivAt (fun s => (simonTranslationGramEquiv A hs hl hcone).symm (F s)) L t := by
  let G := simonTranslationGramEquiv A hs hl hcone
  have hL : G.symm (simonTranslationGramOperator A hs L) = L := by
    rw [← simonTranslationGramEquiv_apply A hs hl hcone]
    exact G.symm_apply_apply L
  exact (G.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hF).congr_deriv hL

end
end Schauder.Analyticity
