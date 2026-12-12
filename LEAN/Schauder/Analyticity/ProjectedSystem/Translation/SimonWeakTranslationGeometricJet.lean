import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationFieldJet
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationInputCore
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationJetEvaluation
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationRepresentative

/-! # Geometric realization of the chart jet of a weak translation trial -/

namespace Schauder.Analyticity

open Filter Metric Module Set
open scoped BesselPotentialSpace ContDiff Topology

noncomputable section

variable {l d k n s b₀ : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ] {R : ℝ}

set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 5
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4500000
set_option maxRecDepth 2400

namespace SimonWeakTranslationTrial

/-- The actual continuous angular height of the weak mixed-space triple. -/
def physicalHeight {t : ℕ} (T : SimonWeakTranslationTrial A k n t R)
    (hs : ∀ θ : Γ, ‖θ.val‖=1) (hm : (finrank ℝ (Vec l):ℝ) / 2 + 2 < (t:ℝ))
    (p : Point n) : C(Γ,Vec d) :=
  weakTranslationFieldRep hs (by linarith) (T.height p)

/-- The continuous height represents the given angular Sobolev class in the
order-zero Hilbert space, where the high projection is defined. -/
theorem physicalHeight_valueJet {t : ℕ} (T : SimonWeakTranslationTrial A k n t R)
    (hs : ∀ θ : Γ, ‖θ.val‖=1) (hm : (finrank ℝ (Vec l):ℝ) / 2 + 2 < (t:ℝ))
    (p : Point n) :
    linkContinuousJetL A (T.physicalHeight hs hm p) = lowerLinkJet A (Nat.zero_le t) (T.height p) := by
  exact (linkContinuousJetL_weakTranslationFieldRep hs (by linarith) (T.height p)).trans
    (lowerLinkSobolevCLM_val A (Nat.zero_le t) (T.height p))

/-- Continuity of evaluation and closedness of the normal fibers preserve
normality of the smooth sections in the Sobolev completion. -/
theorem physicalHeight_normal {t : ℕ} (T : SimonWeakTranslationTrial A k n t R)
    (hs : ∀ θ : Γ, ‖θ.val‖=1) (hm : (finrank ℝ (Vec l):ℝ) / 2 + 2 < (t:ℝ))
    (p : Point n) (θ : Γ) : T.physicalHeight hs hm p θ ∈ sphericalNormalFiber Γ θ := by
  let h : (finrank ℝ (Vec l):ℝ) < 2*((t:ℝ)-2) := by linarith
  let V := (ContinuousMap.evalCLM ℝ θ : C(Γ,Vec d) →L[ℝ] Vec d).comp (weakTranslationFieldRep (A := A) hs h)
  change V (T.height p) ∈ sphericalNormalFiber Γ θ
  refine (denseRange_smoothLinkSobolev A hs t).induction_on (T.height p)
    (p := fun z => V z ∈ sphericalNormalFiber Γ θ)
    ((sphericalNormalFiber Γ θ).isClosed_of_finiteDimensional.preimage V.continuous) ?_
  intro u
  simpa only [V,ContinuousLinearMap.comp_apply,ContinuousMap.evalCLM_apply,weakTranslationFieldRep_smooth]
    using (u.val θ).property

private theorem order_of_chart_order
    (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ)) :
    (finrank ℝ (Vec l):ℝ) / 2 + 2 < ((s+3:ℕ):ℝ) := by
  push_cast at *
  linarith

open private fderiv_trialHeight from Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceTrialJet

/-- On every chart core the real evaluations of the weak-trial input recover all
six covariant slots of the physical height and its actual base and angular derivatives. -/
theorem represents_weakTranslationJetInput (T : SimonWeakTranslationTrial A k n (s+3) R)
    (hs : ∀ θ : Γ, ‖θ.val‖=1) (D : AnnularChartCover A)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ))
    (ξ : SimonFluxCoordinate b₀ n d l → SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l)
    (hξ : ∀ z, ∑ j, simonFluxJetCoordinates e z j • ξ j = z)
    {p : Point n} (hp : p ∈ cylinder n R) :
    RepresentsTranslationJet D hm ξ ((D.weakTranslationDivergenceInput hs e hm T.height T.center T.label p).1)
      (fun i x => simonTranslationCovariantTrialJet A T.center T.label
        (T.physicalHeight hs (order_of_chart_order hm)) p (D.index i) x) := by
  intro i x hx
  let hs' : (finrank ℝ (Vec l):ℝ) / 2 + 2 < ((s+3:ℕ):ℝ) := order_of_chart_order hm
  let hj : (finrank ℝ (Vec l):ℝ) < 2*(((s+3:ℕ):ℝ)-2) := by linarith only [hs']
  let θ := A.param (D.index i) x
  let F := weakTranslationFieldRep (A := A) hs hj
  let H := T.physicalHeight hs hs'
  let V := (ContinuousMap.evalCLM ℝ θ : C(Γ,Vec d) →L[ℝ] Vec d).comp F
  let W (j : Fin (n+1)) := rCylGradient T.divided p j
  let g : SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d :=
    (T.label p,fderiv ℝ T.center p,p.1 • fderiv ℝ T.label p)
  let z : SimonFluxSobolevInput A k n s := lowerSimonFluxSobolevInputCLM A k n s
    (g,T.divided p,fun j => lowerLinkSobolevCLM A (show s+2 ≤ s+3 by omega) (W j))
  change (∀ a, _ = _) ∧ chartBesselRealJet hm (Nat.cast_nonneg (s+1)) ξ
    (D.angularFluxInputCLM hs k n s e hm z i) x = simonTranslationCovariantTrialJet A T.center T.label H p (D.index i) x
  refine ⟨D.angularFluxInputCLM_eval_real hs e hm z i hx,?_⟩
  obtain ⟨J,hJ⟩ := exists_weakTranslationFieldFDeriv (A := A) hs hj (D.index i)
    (closedBall_subset_simonAngularSource D i hx)
  have hVs (u : SmoothNormalSection A) : V (smoothLinkSobolev A hs (s+3) u) = (u.val θ).val :=
    weakTranslationFieldRep_smooth hs hj u θ
  have hJs (u : SmoothNormalSection A) : J (smoothLinkSobolev A hs (s+3) u) =
      fderiv ℝ (fun y => (u.val (A.param (D.index i) y)).val) x := by
    have he (y : Vec l) := weakTranslationFieldRep_smooth hs hj u (A.param (D.index i) y)
    simpa only [he] using (hJ (smoothLinkSobolev A hs (s+3) u)).fderiv.symm
  let S := simonTranslationChartShear (E := ↥(linkDegreeOneSubspace A k)) (n := n) A (D.index i) x
  apply (D.weakTranslationJetL_apply hs e hm ξ i x z).symm.trans
  apply S.injective
  change S (D.weakTranslationJetL hs e hm ξ i x z) = S (S.symm _)
  rw [S.apply_symm_apply]
  rw [show S (D.weakTranslationJetL hs e hm ξ i x z) = _ from
    D.weakTranslationJetL_eq_physical_slots hs e hm ξ hξ i hx g V J hVs hJs (T.divided p) W]
  have hq (y : Point n) : V (T.divided y) = y.1⁻¹ • H y θ := V.map_smul y.1⁻¹ (T.height y)
  have hJp : J (T.divided p) = p.1⁻¹ • fderiv ℝ (fun y => H p (A.param (D.index i) y)) x := by
    rw [divided,map_smul]
    exact congrArg (p.1⁻¹ • ·) (hJ (T.height p)).fderiv.symm
  have hnear := (cylinderOpens n R).isOpen.mem_nhds hp
  have hd := (T.contDiffOn_divided.contDiffAt hnear).differentiableAt (by norm_num)
  have hH : DifferentiableAt ℝ (fun y => H y θ) p :=
    V.differentiableAt.comp p ((T.contDiffOn_height.contDiffAt hnear).differentiableAt (by norm_num))
  have hW (j : Fin (n+1)) : V (W j) =
      p.1 • dirDeriv (coordDir n j) (fun y => y.1⁻¹ • H y θ) p := by
    change V (p.1 • fderiv ℝ T.divided p (coordDir n j)) = _
    rw [map_smul]
    change _ = p.1 • fderiv ℝ (fun y => y.1⁻¹ • H y θ) p (coordDir n j)
    rw [← funext hq]
    exact congrArg (p.1 • ·) (congrArg (fun L : Point n →L[ℝ] Vec d => L (coordDir n j))
      (V.fderiv_comp_left hd)).symm
  have hbase : fderiv ℝ (fun y => H y θ) p =
      ∑ j, (simonBaseCoordinate n j).smulRight (V (W j) + (coordDir n j).1 • V (T.divided p)) := by
    apply ContinuousLinearMap.ext
    intro u
    conv_lhs => rw [← sum_simonBaseCoordinate_smul_coordDir u]
    simp only [map_sum,map_smul,sum_apply,ContinuousLinearMap.smulRight_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [hW,hq,fderiv_trialHeight _ hp.1.1 hH]
  change (g.1,g.2.1,g.2.2,V (T.divided p),_, J (T.divided p)) =
    (T.label p,fderiv ℝ T.center p,p.1 • fderiv ℝ T.label p,p.1⁻¹ • H p θ,
      fderiv ℝ (fun y => H y θ) p,p.1⁻¹ • fderiv ℝ (fun y => H p (A.param (D.index i) y)) x)
  rw [← hbase,hq,hJp]

end SimonWeakTranslationTrial
end
end Schauder.Analyticity
