import Schauder.Geometry.Sphere.Jets.HmCompactAllOrderJetComparison
import Schauder.Geometry.Sphere.Sobolev.HmSmoothSobolevRealization
import Schauder.Geometry.Sphere.Sobolev.HmWeightedJetLinearity

/-! Finite coefficient bounds extend to completed sphere Sobolev spaces. -/

namespace Schauder

open MeasureTheory Set
open scoped InnerProductSpace

/-- Extend a weighted coefficient bound by density of the smooth tangent
jet core, using only the continuous order-zero restriction map. -/
theorem sum_weighted_sq_hmValue_coeff_le_of_smooth {s : ℕ} {I : Type*}
    (A : LinkAtlas 2 hmSphere) (w : I → ℝ) (b : I → LinkJetL2 A 0) (F : Finset I) (C : ℝ)
    (h : ∀ u : SmoothHmTangentSection A,
      (∑ i ∈ F, w i * ⟪b i, (smoothHmTangentSobolev A u.val u.property.1 u.property.2 0).val⟫_ℝ ^ 2) ≤
        (C * ‖smoothHmTangentSobolev A u.val u.property.1 u.property.2 s‖) ^ 2)
    (u : ↥(hmTangentSobolevSubspace A s)) :
    (∑ i ∈ F, w i * ⟪b i, hmLowerJet A (Nat.zero_le s) u.val⟫_ℝ ^ 2) ≤ (C * ‖u‖) ^ 2 := by
  let R := restrictLinkJetCLM A (Nat.zero_le s)
  let lhs (v : LinkJetL2 A s) : ℝ := ∑ i ∈ F, w i * ⟪b i, R v⟫_ℝ ^ 2
  let rhs (v : LinkJetL2 A s) : ℝ := (C * ‖v‖) ^ 2
  have hleft : Continuous lhs := continuous_finsetSum F fun i _ => continuous_const.mul
    ((continuous_const.inner R.continuous).pow 2)
  have hright : Continuous rhs := (continuous_const.mul continuous_norm).pow 2
  have hcore : hmSmoothTangentJets A s ⊆ {v | lhs v ≤ rhs v} := by
    intro v hv
    obtain ⟨z, htan, hsmooth, hz⟩ := hv
    let W := smoothHmTangentSobolev A z htan hsmooth
    have heq : (W s).val = v := by
      ext t
      filter_upwards [ae_smoothHmTangentSobolev A z htan hsmooth t, hz t] with q h₁ h₂
      exact h₁.trans h₂.symm
    have hR : R (W s).val = (W 0).val := by
      exact congrArg Subtype.val
        (lowerHmTangentSobolevCLM_smoothHmTangentSobolev A z htan hsmooth (Nat.zero_le s))
    change (∑ i ∈ F, w i * ⟪b i, R v⟫_ℝ ^ 2) ≤ (C * ‖v‖) ^ 2
    rw [← heq, hR]
    exact h ⟨z, htan, hsmooth⟩
  have hu : u.val ∈ closure (hmSmoothTangentJets A s) := by
    rw [← span_hmSmoothTangentJets_eq A s]
    exact u.property
  rw [← restrictLinkJetCLM_eq_hmLowerJet]
  exact closure_minimal hcore (isClosed_le hleft hright) hu

end Schauder
