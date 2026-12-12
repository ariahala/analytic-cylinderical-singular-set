import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighOrderComparison
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighInputsEvaluation

/-! # Physical evaluation of the reconstructed chart data at full angular order -/

namespace Schauder.Analyticity
open Metric Module Set
open scoped BesselPotentialSpace
noncomputable section
variable {l d k n s b₀ : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 5
set_option maxRecDepth 2000
set_option cleanup.letToHave false

open private weakTranslationFields weakTranslationInputCLM weakTranslationInputCLM_apply
  weakTranslationDivergenceInput_eq_clm weakTranslationGradientCLM weakTranslationLowJetCLM
  from Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationInputs
open private upperFluxInputCLM upperFluxInput_eq_clm from Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighInputsChart
open private SharpFields sharpFields sharpChartInputCLM from Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighSharpInputs
open private represents_chartArray_of_lower weakHighLower_firstSlot weakHighLower_baseSlot
  from Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighOrderComparison
open private lowerLinkSobolevCLM_lowerLinkSobolevCLM from Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceInputsDerivative

private abbrev HigherQ (A : LinkAtlas l Γ) (s : ℕ) :=
  (LinkSobolev A (s+3) × LinkSobolev A (s+3) × LinkTensorSobolev A 2 (s+3)) →L[ℝ] LinkSobolev A (s+5)
private abbrev HigherG (A : LinkAtlas l Γ) (s : ℕ) :=
  (LinkSobolev A (s+3) × LinkTensorSobolev A 1 (s+3)) →L[ℝ] LinkSobolev A (s+4)

private theorem represents_sharp_chart_inputs (D : AnnularChartCover A) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ)) (hm' : finrank ℝ (Vec l) < 2*((s+2:ℕ):ℝ))
    (hM : finrank ℝ (Vec l) < 2*((s+3:ℕ):ℝ)) (hM' : finrank ℝ (Vec l) < 2*((s+4:ℕ):ℝ))
    (ξ : SimonFluxCoordinate b₀ n d l → SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l)
    (hξ : ∀ z, ∑ j, simonFluxJetCoordinates e z j • ξ j = z)
    (Q : HigherQ A s) (G : HigherG A s) {R : ℝ} (T : SimonWeakTranslationTrial A k n (s+3) R)
    {p : Point n} (hp : p ∈ cylinder n R)
    (hQ : lowerLinkSobolevCLM A (show s+3 ≤ s+5 by omega)
      (Q (T.divided p,dirDeriv (radialDir n) T.height p,T.angularHessian p)) = T.divided p)
    (hG : ∀ j, let g := (cylGradient T.height p - radialArrayCLM n _ (T.divided p)) j
      lowerLinkSobolevCLM A (show s+3 ≤ s+4 by omega) (G (g,T.mixedHessian p j)) = g) :
    let Z := D.weakTranslationDivergenceInput hs e hm T.height T.center T.label p
    let Y := T.upperFluxInput D hs e hm' p
    let V := sharpChartInputCLM D hs e hM hM' Q G (sharpFields T p)
    let E (z : SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+1)) i x :=
      chartBesselRealJet hm (Nat.cast_nonneg (s+1)) ξ (z i) x
    let E' (z : SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+2)) i x :=
      chartBesselRealJet hm' (Nat.cast_nonneg (s+2)) ξ (z i) x
    RepresentsTranslationJet D hM ξ V.1.1 (E Z.1) ∧
      (∀ j, RepresentsTranslationJet D hM ξ (V.1.2 j) (E (Z.2 j))) ∧
      RepresentsTranslationJet D hM' ξ V.2 (E' Y) := by
  intro Z Y V E E'
  let x := weakTranslationFields T.height T.center T.label p
  let low := weakTranslationLowJetCLM A k n x.1
  let g := weakTranslationGradientCLM A n s x.2.2
  let q' := Q (T.divided p,dirDeriv (radialDir n) T.height p,T.angularHessian p)
  let g' (j : Fin (n+1)) := G ((cylGradient T.height p - radialArrayCLM n _ (T.divided p)) j,T.mixedHessian p j)
  let a : SimonFluxSobolevInput A k n (s+1) := (low,T.divided p,g)
  let b : SimonFluxSobolevInput A k n (s+3) := (low,q',g')
  have hg (j) : lowerLinkSobolevCLM A (show s+2 ≤ s+4 by omega) (g' j) = g j := by
    calc
      _ = lowerLinkSobolevCLM A (show s+2 ≤ s+3 by omega)
          (lowerLinkSobolevCLM A (show s+3 ≤ s+4 by omega) (g' j)) :=
        (lowerLinkSobolevCLM_lowerLinkSobolevCLM _ _ _).symm
      _ = g j := congrArg (lowerLinkSobolevCLM A (show s+2 ≤ s+3 by omega)) (hG j)
  have hZ := weakTranslationDivergenceInput_eq_clm D hs e hm T.height T.center T.label hp T.contDiffOn_divided
  rw [weakTranslationInputCLM_apply] at hZ
  have hY := upperFluxInput_eq_clm T D hs e hm' hp
  change Y = D.angularFluxInputCLM hs k n (s+1) e hm' a at hY
  dsimp only [Z,E,E']
  rw [hZ]
  refine ⟨weakHighLower_firstSlot D hs e hm hM ξ hξ a b rfl hQ hg,?_,?_⟩
  · intro j
    let M := x.2.1.2.2
    let d := lowerLinkSobolevCLM A (show s+1 ≤ s+3 by omega)
    let H := mapCoordinateArrayCLM (Fin (n+1)) (mapCoordinateArrayCLM (Fin (n+1)) d) M
    let a' : SimonWeightedBaseBlocks A k n (s+1) := (x.1.2.2,x.2.1.1,x.2.1.2.1,H,g)
    let b' : SimonWeightedBaseBlocks A k n (s+3) := (x.1.2.2,x.2.1.1,x.2.1.2.1,M,g')
    exact weakHighLower_baseSlot D hs e hm hM ξ hξ a' b' rfl rfl rfl (fun _ _ => rfl) hg j
  · rw [hY]
    exact represents_chartArray_of_lower D hs e hm' hM' (by omega) ξ hξ a b rfl hQ hg

end
end Schauder.Analyticity
