import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationWeightedInputs

/-! # Chart inputs for the translation divergence -/

namespace Schauder.Analyticity

open Filter Metric Module Set
open scoped BesselPotentialSpace ContDiff ENNReal NNReal Topology

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option synthInstance.maxSize 768
set_option maxSynthPendingDepth 5
set_option maxRecDepth 1200
set_option synthInstance.maxHeartbeats 180000

/-- Forget the extra angular derivative in both height inputs before chart localization. -/
def lowerSimonFluxSobolevInputCLM (A : LinkAtlas l Γ) (k n s : ℕ) :
    SimonFluxSobolevInput A k n (s+1) →L[ℝ] SimonFluxSobolevInput A k n s := by
  let X := SimonFluxSobolevInput A k n (s+1)
  let G : X →L[ℝ] SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d := ContinuousLinearMap.fst ℝ _ _
  let S : X →L[ℝ] LinkSobolev A (s+3) × (Fin (n+1) → LinkSobolev A (s+2)) :=
    ContinuousLinearMap.snd ℝ _ _
  let Q := (lowerLinkSobolevCLM A (show s+2 ≤ s+3 by omega)).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp S)
  let W : X →L[ℝ] (Fin (n+1) → LinkSobolev A (s+1)) :=
    ContinuousLinearMap.pi fun j => (lowerLinkSobolevCLM A (show s+1 ≤ s+2 by omega)).comp
      ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.snd ℝ _ _).comp S))
  exact G.prod (Q.prod W)

/-- The normalized first jet localized at one order below its maximal regularity. -/
def AnnularChartCover.translationDivergenceJetInput (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {b₀ : ℕ}
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ))
    (z₀ : Point n → Vec d) (z₁ : Point n → ↥(linkDegreeOneSubspace A k))
    (Q : Point n → LinkSobolev A (s+3)) (G : Point n → Fin (n+1) → LinkSobolev A (s+2))
    (p : Point n) : SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+1) :=
  D.angularFluxInputCLM hsphere k n s e hm
    (lowerSimonFluxSobolevInputCLM A k n s
      ((z₁ p, fderiv ℝ z₀ p, p.1 • fderiv ℝ z₁ p), Q p, G p))

/-- Chart arrays for all radius-weighted base derivatives at the common jet order. -/
def AnnularChartCover.translationDivergenceBaseInput (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {b₀ : ℕ}
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ))
    (zH : Point n → LinkSobolev A (s+1)) (z₀ : Point n → Vec d)
    (z₁ : Point n → ↥(linkDegreeOneSubspace A k)) (G : Point n → Fin (n+1) → LinkSobolev A (s+2))
    (p : Point n) (a : Fin (n+1)) :
    SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+1) :=
  D.angularFluxInputCLM hsphere k n s e hm
    (simonWeightedBaseInputCLM A k n (s+1)
      (rCylGradient z₁ p, weightedHessian z₀ p, rSqCylHessian z₁ p, weightedHessian zH p, G p) a)

end
end Schauder.Analyticity
