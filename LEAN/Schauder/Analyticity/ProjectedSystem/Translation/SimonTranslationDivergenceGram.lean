import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceEquation
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxMixedNorm

/-! # The inverse translation Gram map in the mixed source norm -/
namespace Schauder.Analyticity

open Metric Module Set
open scoped ENNReal NNReal
noncomputable section

variable {d l n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

open private cylHolder_array_of_component_bound from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxMixedNorm

/-- Reconstructs the signed translation forcing from its tested Euler divergences. -/
def simonTranslationDivergenceGram (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hl : 0 < l) (hc : is_minimal_cone_link A) :
    (Fin (finrank ℝ (Vec d)) → ℝ) →L[ℝ] Vec d :=
  -((simonTranslationGramEquiv A hs hl hc).symm.toContinuousLinearMap.comp
    (∑ i, (ContinuousLinearMap.proj (R := ℝ) i).smulRight ((stdOrthonormalBasis ℝ (Vec d)) i)))

theorem simonTranslationDivergenceGram_apply (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hl : 0 < l) (hc : is_minimal_cone_link A) (u : Fin (finrank ℝ (Vec d)) → ℝ) :
    simonTranslationDivergenceGram A hs hl hc u =
      -((simonTranslationGramEquiv A hs hl hc).symm
        (∑ i, u i • (stdOrthonormalBasis ℝ (Vec d)) i)) := by
  simp [simonTranslationDivergenceGram]

/-- A common scalar bound on the standard translation tests gives a bound on
the vector source, including increments across the base cylinder. -/
theorem cylHolder_translationDivergenceGram_le (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hl : 0 < l) (hc : is_minimal_cone_link A) (α : ℝ≥0) (R B : ℝ) (hB : 0 ≤ B)
    (u : Point n → Fin (finrank ℝ (Vec d)) → ℝ)
    (h : ∀ i, cylHolder α R (fun p => u p i) ≤ ENNReal.ofReal B) :
    let T := simonTranslationDivergenceGram A hs hl hc
    cylHolder α R (fun p => T (u p)) ≤ ENNReal.ofReal ((2 * ‖T‖) * B) := by
  intro T
  let b : ℝ≥0 := ⟨B,hB⟩
  have hb : (b : ℝ≥0∞) = ENNReal.ofReal B := by
    change (b : ℝ≥0∞) = ENNReal.ofReal (b : ℝ)
    rw [ENNReal.ofReal_coe_nnreal]
  have hu := cylHolder_array_of_component_bound α R u b (fun i => (h i).trans_eq hb.symm)
  apply (cylHolder_comp_clm_le T (B := ‖T‖₊) le_rfl α R u).trans
  refine (mul_le_mul_right hu _).trans_eq ?_
  rw [show 2 * ‖T‖ * B = ‖T‖ * (b+b : ℝ≥0) by change 2 * ‖T‖ * B = ‖T‖ * (B+B); ring,
    ENNReal.ofReal_mul T.opNorm_nonneg, ENNReal.ofReal_coe_nnreal]
  change _ = ENNReal.ofReal (‖T‖₊ : ℝ) * _
  rw [ENNReal.ofReal_coe_nnreal]

end
end Schauder.Analyticity
