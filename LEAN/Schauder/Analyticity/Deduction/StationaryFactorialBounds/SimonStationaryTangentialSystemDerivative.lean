import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialSystemDerivativeTrial
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialTrialJet

/-! # Axial derivatives preserve the full stationary linear system -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxSynthPendingDepth 5
set_option maxHeartbeats 2400000
set_option maxRecDepth 2000
set_option cleanup.letToHave false

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {R S : ℝ}

local instance stationaryDerivativeSystemMixedArgumentsNormedAddCommGroup (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedAddCommGroup (SimonMixedArguments A k n s) := inferInstance
local instance stationaryDerivativeSystemMixedArgumentsNormedSpace (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedSpace ℝ (SimonMixedArguments A k n s) := inferInstance

/-- Uniform signed-quotient estimates propagate the classical equations, the
full angular Jacobi graph and both weak identities to the actual coordinate
derivative. The translation derivative is anchored by the original gradient. -/
theorem MinimalLinearSystemOn.exists_axialDerivativeTrial
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hs₂ : 2 ≤ s) (hk : 2 ≤ k) (hR : 0 < R)
    (T : SimonWeakTranslationTrial A k n s S)
    {fH gH : Point n → LinkSobolev A s} {f₀ g₀ : Point n → Vec d}
    {f₁ g₁ : Point n → ↥(linkDegreeOneSubspace A k)}
    (h : MinimalLinearSystemOn A k S T.height fH T.center f₀ T.label f₁)
    (j : Fin n) (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)))
    (α B : ℝ≥0) (hα : 0 < α) (hα₁ : α ≤ 1) (hT : T.mixedSeminorm α < ⊤) :
    let v : Vec n := EuclideanSpace.single j 1
    ∀ (hfit : ∀ i, ‖t i • v‖ + R ≤ S),
    (∀ i, (T.diffQuotTrial hs (t i) v (hfit i)).mixedSeminorm α ≤ (B : ℝ≥0∞)) →
    HasAxialDerivativeOn v R fH gH → HasAxialDerivativeOn v R f₀ g₀ →
    HasAxialDerivativeOn v R f₁ g₁ → cylMinimalYOn A k α 1 (cylinder n R) gH g₀ g₁ < ⊤ →
    ∃ D : SimonWeakTranslationTrial A k n s R,
      D.height = dirDeriv (0,v) T.height ∧ D.center = dirDeriv (0,v) T.center ∧
      D.label = dirDeriv (0,v) T.label ∧ D.mixedSeminorm α ≤ 8 * (B : ℝ≥0∞) ∧
      HasAxialDerivativeOn v R T.mixedArguments D.mixedArguments ∧
      MinimalLinearSystemOn A k R D.height gH D.center g₀ D.label g₁ := by
  intro v hfit hX hgH hg₀ hg₁ hY
  obtain ⟨D,hDH,hD₀,hD₁,hD,hArgs⟩ := T.exists_axialDerivativeTrial_mixedArguments hs hs₂ v
    ht hfit α B hα hα₁ hT hX
  obtain ⟨hH,h₀,h₁⟩ := T.axialDerivativeTrial_jet_limits hs v ht hfit α B hα hα₁ hX
  refine ⟨D,hDH,hD₀,hD₁,hD,hArgs,?_⟩
  exact h.axialDerivativeTrial_of_limits hs hs₂ hk hR T j t ht α hT D hfit hDH hD₀ hD₁
    (hD.trans_lt (ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top)) hH h₀ h₁ hgH hg₀ hg₁ hY

end
end Schauder.Analyticity
