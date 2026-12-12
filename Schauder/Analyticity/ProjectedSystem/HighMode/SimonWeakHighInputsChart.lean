import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationInputs
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationTrial

/-! # Angular flux inputs of weak high-mode trials -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ContDiff ENNReal NNReal Topology

noncomputable section

variable {l d k n s b₀ : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option synthInstance.maxSize 768
set_option maxSynthPendingDepth 5
set_option maxRecDepth 1200
set_option synthInstance.maxHeartbeats 180000

open private WeakTranslationFields Row weakTranslationFields weakTranslationLowJetCLM
  weakTranslationGradientCLM cylHolder_weakTranslationFields_le
  from Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationInputs
open private weakTranslationDivided weakTranslationGradient from Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationInputCore
open private gradient_sub_at weightedHessian_sub_at from Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceInputs
open private exists_tripleChartScale from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxForTriples

private def upperFluxInputCLM (D : AnnularChartCover A) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+2 : ℕ) : ℝ)) :
    WeakTranslationFields A k n s →L[ℝ] SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+2) := by
  let X := WeakTranslationFields A k n s
  let F := LinkSobolev A (s+3)
  let low := (ContinuousLinearMap.fst ℝ _ _ : X →L[ℝ] _)
  let high : X →L[ℝ] F × Row n F :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let Q := (ContinuousLinearMap.fst ℝ _ _).comp high
  let G := (weakTranslationGradientCLM A n s).comp high
  exact (D.angularFluxInputCLM hs k n (s+1) e hm).comp
    (((weakTranslationLowJetCLM A k n).comp low).prod (Q.prod G))

/-- The angular-flux chart array with one Sobolev derivative available for
angular divergence. Its input uses the actual divided height and base gradient. -/
def SimonWeakTranslationTrial.upperFluxInput {R : ℝ}
    (T : SimonWeakTranslationTrial A k n (s+3) R) (D : AnnularChartCover A)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+2 : ℕ) : ℝ)) (p : Point n) :
    SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+2) :=
  D.angularFluxInputCLM hs k n (s+1) e hm
    ((T.label p,fderiv ℝ T.center p,p.1 • fderiv ℝ T.label p), T.divided p,
      fun j => lowerLinkSobolevCLM A (show s+2 ≤ s+3 by omega) (rCylGradient T.divided p j))

set_option maxHeartbeats 1600000 in
private theorem upperFluxInput_eq_clm {R : ℝ} (T : SimonWeakTranslationTrial A k n (s+3) R)
    (D : AnnularChartCover A) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+2 : ℕ) : ℝ)) {p : Point n} (hp : p ∈ cylinder n R) :
    T.upperFluxInput D hs e hm p = upperFluxInputCLM D hs e hm
      (weakTranslationFields T.height T.center T.label p) := by
  have hopen := (cylinderOpens n R).isOpen
  have hz : EqOn T.height (fun y => y.1 • T.divided y) (cylinder n R) :=
    fun _ hy => (smul_inv_smul₀ hy.1.1.ne' _).symm
  have hg := (cylinder_jets_eq_of_radial_smul hopen T.contDiffOn_divided hz hp).1
  apply congrArg (D.angularFluxInputCLM hs k n (s+1) e hm)
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · change (_,_,_) = (T.label p, gradientToFDeriv n _ (cylGradient T.center p),
      gradientToFDeriv n _ (p.1 • cylGradient T.label p))
    rw [map_smul, gradientToFDeriv_cylGradient, gradientToFDeriv_cylGradient]
  · funext j
    change _ = lowerLinkSobolevCLM A _
      ((cylGradient T.height p - radialArrayCLM n _ (T.divided p)) j)
    rw [hg, add_sub_cancel_right]

private theorem weakFields_sub {R : ℝ} (T S : SimonWeakTranslationTrial A k n (s+3) R)
    {p : Point n} (hp : p ∈ cylinder n R) :
    weakTranslationFields (T.height - S.height) (T.center - S.center) (T.label - S.label) p =
      weakTranslationFields T.height T.center T.label p - weakTranslationFields S.height S.center S.label p := by
  have hopen : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  have hnear := hopen.mem_nhds hp
  have hc (V : SimonWeakTranslationTrial A k n (s+3) R) := V.contDiffOn_center.contDiffAt hnear
  have hl (V : SimonWeakTranslationTrial A k n (s+3) R) := V.contDiffOn_label.contDiffAt hnear
  have hh (V : SimonWeakTranslationTrial A k n (s+3) R) := V.contDiffOn_height.contDiffAt hnear
  dsimp only [weakTranslationFields, weakTranslationDivided]
  simp only [rCylGradient,rSqCylHessian,Prod.mk_sub_mk,Pi.sub_apply,smul_sub,
    gradient_sub_at _ _ ((hc T).differentiableAt (by norm_num)) ((hc S).differentiableAt (by norm_num)),
    gradient_sub_at _ _ ((hl T).differentiableAt (by norm_num)) ((hl S).differentiableAt (by norm_num)),
    gradient_sub_at _ _ ((hh T).differentiableAt (by norm_num)) ((hh S).differentiableAt (by norm_num)),
    weightedHessian_sub_at _ _ (hc T) (hc S), weightedHessian_sub_at _ _ (hl T) (hl S),
    weightedHessian_sub_at _ _ (hh T) (hh S)]

set_option maxHeartbeats 1800000 in
/-- The actual mixed seminorm at order `s+3` controls the angular input at order
`s+2` and its two-trial difference, uniformly in the base radius. -/
theorem AnnularChartCover.exists_mixedBounds_weakUpperFluxInput (D : AnnularChartCover A)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+2 : ℕ) : ℝ)) :
    ∃ L : ℝ, 0 < L ∧ ∀ (α : ℝ≥0) {R : ℝ} (T S : SimonWeakTranslationTrial A k n (s+3) R)
      (B Δ : ℝ≥0), T.mixedSeminorm α ≤ (B : ℝ≥0∞) → S.mixedSeminorm α ≤ (B : ℝ≥0∞) →
      T.mixedDifference S α ≤ (Δ : ℝ≥0∞) →
      cylHolder α R (T.upperFluxInput D hs e hm) ≤ ENNReal.ofReal (L * (B : ℝ)) ∧
      cylHolder α R (S.upperFluxInput D hs e hm) ≤ ENNReal.ofReal (L * (B : ℝ)) ∧
      cylHolder α R (fun p => T.upperFluxInput D hs e hm p - S.upperFluxInput D hs e hm p) ≤
        ENNReal.ofReal (L * (Δ : ℝ)) := by
  let F := upperFluxInputCLM D hs e hm
  obtain ⟨L,hL,h⟩ := exists_tripleChartScale F 8
  refine ⟨L,hL,?_⟩
  intro α R T S B Δ hT hS hΔ
  have one (V : SimonWeakTranslationTrial A k n (s+3) R) (hV : V.mixedSeminorm α ≤ (B : ℝ≥0∞)) :
      cylHolder α R (V.upperFluxInput D hs e hm) ≤ ENNReal.ofReal (L * (B : ℝ)) :=
    (cylHolder_congr α R (fun _ hp => upperFluxInput_eq_clm V D hs e hm hp)).trans_le
      (h α R B _ (cylHolder_weakTranslationFields_le α R B hV))
  refine ⟨one T hT,one S hS,?_⟩
  let g := weakTranslationFields (T.height - S.height) (T.center - S.center) (T.label - S.label)
  refine (cylHolder_congr α R (v := F ∘ g) ?_).trans_le
    (h α R Δ g (cylHolder_weakTranslationFields_le α R Δ hΔ))
  intro p hp
  change T.upperFluxInput D hs e hm p - S.upperFluxInput D hs e hm p = F (g p)
  rw [upperFluxInput_eq_clm T D hs e hm hp, upperFluxInput_eq_clm S D hs e hm hp]
  change F _ - F _ = F (g p)
  rw [← map_sub, show g p = _ from weakFields_sub T S hp]

end
end Schauder.Analyticity
