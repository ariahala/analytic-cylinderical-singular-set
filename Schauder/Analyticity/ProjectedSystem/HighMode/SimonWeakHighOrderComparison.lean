import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighSharpInputs

/-! # Full and reduced chart arrays represent the same physical jets -/

namespace Schauder.Analyticity
open Metric Module Set
open scoped BesselPotentialSpace
noncomputable section

variable {l d k n s t b₀ : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 768
set_option maxRecDepth 1800
set_option cleanup.letToHave false

open private WeakTranslationFields weakTranslationFields weakTranslationLowJetCLM
  weakTranslationInputCLM weakTranslationInputCLM_apply weakTranslationGradientCLM
  from Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationInputs
open private upperFluxInputCLM from Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighInputsChart
open private SharpFields sharpChartInputCLM from Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighSharpInputs
open private lowerLinkSobolevCLM_lowerLinkSobolevCLM from Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceInputsDerivative

/-- Every coordinate of a represented Sobolev jet is real. Its evaluated
finite-dimensional jet is preserved under an angular Sobolev lowering. -/
private theorem represents_chartArray_of_lower (D : AnnularChartCover A) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ)) (hm' : finrank ℝ (Vec l) < 2*((t+1:ℕ):ℝ)) (hst : s ≤ t)
    (ξ : SimonFluxCoordinate b₀ n d l → SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l)
    (hξ : ∀ z, ∑ j, simonFluxJetCoordinates e z j • ξ j = z)
    (a : SimonFluxSobolevInput A k n s) (b : SimonFluxSobolevInput A k n t)
    (ha : a.1 = b.1)
    (hq : lowerLinkSobolevCLM A (show s+2 ≤ t+2 by omega) b.2.1 = a.2.1)
    (hw : ∀ j, lowerLinkSobolevCLM A (show s+1 ≤ t+1 by omega) (b.2.2 j) = a.2.2 j) :
    RepresentsTranslationJet D hm' ξ (D.angularFluxInputCLM hs k n t e hm' b)
      (fun i x => chartBesselRealJet hm (Nat.cast_nonneg (s+1)) ξ
        (D.angularFluxInputCLM hs k n s e hm a i) x) := by
  intro i x hx
  refine ⟨fun c => D.angularFluxInputCLM_eval_real hs e hm' b i hx c,?_⟩
  let c : SimonFluxSobolevInput A k n s := (b.1,
    lowerLinkSobolevCLM A (show s+2 ≤ t+2 by omega) b.2.1,
    fun j => lowerLinkSobolevCLM A (show s+1 ≤ t+1 by omega) (b.2.2 j))
  have hc : c = a := Prod.ext ha.symm (Prod.ext hq (funext hw))
  have h := D.weakTranslationJetL_lower_order hs e hm hm' hst ξ hξ i hx b.1 b.2.1 b.2.2
  exact (D.weakTranslationJetL_apply hs e hm' ξ i x b).symm.trans
    (h.symm.trans ((congrArg (D.weakTranslationJetL hs e hm ξ i x) hc).trans
      (D.weakTranslationJetL_apply hs e hm ξ i x a)))

private theorem weakHighLower_firstSlot (D : AnnularChartCover A) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ)) (hM : finrank ℝ (Vec l) < 2*((s+3:ℕ):ℝ))
    (ξ : SimonFluxCoordinate b₀ n d l → SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l)
    (hξ : ∀ z, ∑ j, simonFluxJetCoordinates e z j • ξ j = z)
    (a : SimonFluxSobolevInput A k n (s+1)) (b : SimonFluxSobolevInput A k n (s+3))
    (h₀ : a.1 = b.1)
    (hq : lowerLinkSobolevCLM A (show s+3 ≤ s+5 by omega) b.2.1 = a.2.1)
    (hw : ∀ j, lowerLinkSobolevCLM A (show s+2 ≤ s+4 by omega) (b.2.2 j) = a.2.2 j) :
    RepresentsTranslationJet D hM ξ
      (D.angularFluxInputCLM hs k n (s+2) e hM (lowerSimonFluxSobolevInputCLM A k n (s+2) b))
      (fun i x => chartBesselRealJet hm (Nat.cast_nonneg (s+1)) ξ
        (D.angularFluxInputCLM hs k n s e hm (lowerSimonFluxSobolevInputCLM A k n s a) i) x) := by
  apply represents_chartArray_of_lower D hs e hm hM (by omega) ξ hξ
  · exact h₀
  · change lowerLinkSobolevCLM A _ (lowerLinkSobolevCLM A _ b.2.1) = lowerLinkSobolevCLM A _ a.2.1
    rw [← hq,lowerLinkSobolevCLM_lowerLinkSobolevCLM,lowerLinkSobolevCLM_lowerLinkSobolevCLM]
  · intro j
    change lowerLinkSobolevCLM A _ (lowerLinkSobolevCLM A _ (b.2.2 j)) = lowerLinkSobolevCLM A _ (a.2.2 j)
    rw [← hw j,lowerLinkSobolevCLM_lowerLinkSobolevCLM,lowerLinkSobolevCLM_lowerLinkSobolevCLM]

private theorem weakHighLower_baseSlot (D : AnnularChartCover A) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ)) (hM : finrank ℝ (Vec l) < 2*((s+3:ℕ):ℝ))
    (ξ : SimonFluxCoordinate b₀ n d l → SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l)
    (hξ : ∀ z, ∑ j, simonFluxJetCoordinates e z j • ξ j = z)
    (a : SimonWeightedBaseBlocks A k n (s+1)) (b : SimonWeightedBaseBlocks A k n (s+3))
    (he : a.1 = b.1) (he₀ : a.2.1 = b.2.1) (he₁ : a.2.2.1 = b.2.2.1)
    (hh : ∀ j i, lowerLinkSobolevCLM A (show s+1 ≤ s+3 by omega) (b.2.2.2.1 j i) = a.2.2.2.1 j i)
    (hg : ∀ j, lowerLinkSobolevCLM A (show s+2 ≤ s+4 by omega) (b.2.2.2.2 j) = a.2.2.2.2 j)
    (j : Fin (n+1)) :
    RepresentsTranslationJet D hM ξ
      (D.angularFluxInputCLM hs k n (s+2) e hM (simonWeightedBaseInputCLM A k n (s+3) b j))
      (fun i x => chartBesselRealJet hm (Nat.cast_nonneg (s+1)) ξ
        (D.angularFluxInputCLM hs k n s e hm (simonWeightedBaseInputCLM A k n (s+1) a j) i) x) := by
  apply represents_chartArray_of_lower D hs e hm hM (by omega) ξ hξ
  · simp only [simonWeightedBaseInputCLM_apply,he,he₀,he₁]
  · exact hg j
  · intro i
    simp only [simonWeightedBaseInputCLM_apply,map_sub,map_smul,hh,←hg j,lowerLinkSobolevCLM_lowerLinkSobolevCLM]

end
end Schauder.Analyticity
