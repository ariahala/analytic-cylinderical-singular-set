import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationGeometricJet

/-! # Compatibility of the physical chart jet across Sobolev orders -/

namespace Schauder.Analyticity

open Metric Module Set
open scoped BesselPotentialSpace

noncomputable section

variable {l d k n s t b₀ : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 768

/-- Closed-core evaluation of the localized first jet commutes with lowering the
orders of the height and its weighted gradient. Both sides have exactly the
same evaluation on the dense smooth core. -/
theorem AnnularChartCover.weakTranslationJetL_lower_order (D : AnnularChartCover A)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ)) (hm' : finrank ℝ (Vec l) < 2*((t+1:ℕ):ℝ))
    (hst : s ≤ t)
    (ξ : SimonFluxCoordinate b₀ n d l → SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l)
    (hξ : ∀ z, ∑ j, simonFluxJetCoordinates e z j • ξ j = z)
    (i : Fin D.count) {x : Vec l} (hx : x ∈ closedBall (D.center i) (D.radius i))
    (g : SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d)
    (q : LinkSobolev A (t+2)) (w : Fin (n+1) → LinkSobolev A (t+1)) :
    D.weakTranslationJetL hs e hm ξ i x
      (g,lowerLinkSobolevCLM A (show s+2 ≤ t+2 by omega) q,
        fun j => lowerLinkSobolevCLM A (show s+1 ≤ t+1 by omega) (w j)) =
      D.weakTranslationJetL hs e hm' ξ i x (g,q,w) := by
  let X := LinkSobolev A (t+2) × (Fin (n+1) → LinkSobolev A (t+1))
  let F (y : X) := D.weakTranslationJetL hs e hm ξ i x
    (g,lowerLinkSobolevCLM A (show s+2 ≤ t+2 by omega) y.1,
      fun j => lowerLinkSobolevCLM A (show s+1 ≤ t+1 by omega) (y.2 j))
  let G (y : X) := D.weakTranslationJetL hs e hm' ξ i x (g,y)
  have hq : Continuous (fun y : X => lowerLinkSobolevCLM A (show s+2 ≤ t+2 by omega) y.1) :=
    (lowerLinkSobolevCLM A _).continuous.comp continuous_fst
  have hw : Continuous (fun y : X => fun j => lowerLinkSobolevCLM A (show s+1 ≤ t+1 by omega) (y.2 j)) :=
    continuous_pi fun j => (lowerLinkSobolevCLM A _).continuous.comp ((continuous_apply j).comp continuous_snd)
  have hF : Continuous F := (D.weakTranslationJetL hs e hm ξ i x).continuous.comp
    (continuous_const.prodMk (hq.prodMk hw))
  have hG : Continuous G := (D.weakTranslationJetL hs e hm' ξ i x).continuous.comp
    (continuous_const.prodMk continuous_id)
  change F (q,w) = G (q,w)
  refine (denseRange_simonSmoothAngularInputs (n := n) (s := t) hs).induction_on (q,w)
    (p := fun y => F y = G y) (isClosed_eq hF hG) ?_
  rintro ⟨u,v⟩
  dsimp only [F,G]
  simp only [lowerLinkSobolevCLM_smoothLinkSobolev,D.weakTranslationJetL_smooth hs e hm ξ hξ i hx,
    D.weakTranslationJetL_smooth hs e hm' ξ hξ i hx]

end
end Schauder.Analyticity
