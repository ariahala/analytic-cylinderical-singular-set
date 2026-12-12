import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighInputsChart
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighRemainderJetOrder

/-! # Physical evaluation of the angular high-source chart input -/

namespace Schauder.Analyticity.SimonWeakTranslationTrial

open Metric Module Set
open scoped BesselPotentialSpace

noncomputable section

variable {l d k n s b₀ : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ] {R : ℝ}

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 5
set_option synthInstance.maxHeartbeats 160000

/-- The extra chart derivative used for angular divergence retains the real
pointwise covariant jet of the continuous physical representative at each core. -/
theorem represents_upperFluxInput (T : SimonWeakTranslationTrial A k n (s+3) R)
    (hs : ∀ θ : Γ, ‖θ.val‖=1) (D : AnnularChartCover A)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ)) (hm' : finrank ℝ (Vec l) < 2*((s+2:ℕ):ℝ))
    (ξ : SimonFluxCoordinate b₀ n d l → SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l)
    (hξ : ∀ z, ∑ j, simonFluxJetCoordinates e z j • ξ j = z)
    {p : Point n} (hp : p ∈ cylinder n R) :
    RepresentsTranslationJet D hm' ξ (T.upperFluxInput D hs e hm' p)
      (fun i x => simonTranslationCovariantTrialJet A T.center T.label
        (T.physicalHeight hs (by push_cast at hm ⊢; linarith)) p (D.index i) x) := by
  intro i x hx
  let g : SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d :=
    (T.label p,fderiv ℝ T.center p,p.1 • fderiv ℝ T.label p)
  let w (j : Fin (n+1)) := lowerLinkSobolevCLM A (show s+2 ≤ s+3 by omega) (rCylGradient T.divided p j)
  let z : SimonFluxSobolevInput A k n (s+1) := (g,T.divided p,w)
  obtain ⟨_,hphys⟩ := T.represents_weakTranslationJetInput hs D e hm ξ hξ hp i x hx
  refine ⟨D.angularFluxInputCLM_eval_real hs e hm' z i hx, ?_⟩
  apply (D.weakTranslationJetL_apply hs e hm' ξ i x z).symm.trans
  apply (D.weakTranslationJetL_lower_order hs e hm hm' (Nat.le_succ s) ξ hξ i hx g (T.divided p) w).symm.trans
  exact (D.weakTranslationJetL_apply hs e hm ξ i x (lowerSimonFluxSobolevInputCLM A k n s z)).trans hphys

end
end Schauder.Analyticity.SimonWeakTranslationTrial
