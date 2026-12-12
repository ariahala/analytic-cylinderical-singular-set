import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationIdentification
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationInputs
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceCover

/-! # The physical translation source against compact base tests -/
namespace Schauder.Analyticity
open BesselPotentialSpace Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ContDiff ENNReal InnerProductSpace NNReal Topology
noncomputable section
variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖=1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}
open private norm_le_of_tripleHolder from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxForTriples
set_option cleanup.letToHave false
set_option synthInstance.maxSize 768
set_option maxSynthPendingDepth 5
set_option maxRecDepth 1400
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2200000

/-- Against each translation basis test, the original physical source represents
the negative conical divergence of the angular area Taylor current on the
positive-radius cylinder. Both sides use the weak triple's geometric height. -/
theorem HasSimonGaugeModelGeometry.exists_weakTranslationSource_tested
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0=0)
    (chart : NormalizedLinkChart A k) (D : AnnularChartCover A) (hk : k=l+1)
    (hl : 0<l) (hc : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (hm : (finrank ℝ (Vec l):ℝ)/2 + 2 < (s:ℝ)) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (α : ℝ≥0) {R : ℝ} (T : SimonWeakTranslationTrial A k n s R),
      T.mixedSeminorm α < (δ : ℝ≥0∞) →
      ∀ (i : Fin (finrank ℝ (Vec d))) (φ : Point n → ℝ), ContDiff ℝ ∞ φ →
        HasCompactSupport φ → tsupport φ ⊆ cylinder n R →
      let w := stdOrthonormalBasis ℝ (Vec d) i
      let H := T.physicalHeight hs hm
      (∫ p in cylinder n R, ∑ j, dirDeriv (coordDir n j) φ p *
        (p.1^(k-1) * simonTranslationTaylorMoment D v hk j w
          (fun a x => simonTranslationCovariantTrialJet A T.center T.label H p (D.index a) x))) =
        ∫ p in cylinder n R, φ p * (p.1^(k-2) * ⟪w,simonTranslationGramOperator A hs
          (simonTranslationSource A hs D v hk hl hc T.center T.label H p)⟫_ℝ) := by
  classical
  have hs₃ : 3 ≤ s := by
    by_contra! h
    have h' : (s:ℝ) ≤ 2 := by exact_mod_cast (show s ≤ 2 by omega)
    linarith only [hm,h',Nat.cast_nonneg (α := ℝ) (finrank ℝ (Vec l))]
  obtain ⟨t,rfl⟩ : ∃ t, s=t+3 := ⟨s-3,by omega⟩
  have hchart : (finrank ℝ (Vec l):ℝ) < 2*((t+1:ℕ):ℝ) := by push_cast at hm ⊢; linarith only [hm]
  let E := ↥(linkDegreeOneSubspace A k)
  let _ : FiniteDimensional ℝ E := finiteDimensional_linkDegreeOneSubspace A hs k
  let e := Module.finBasis ℝ (SimonFluxLowJet E n d)
  obtain ⟨ξ,hξ⟩ := exists_simonFluxCoordinate_vectors (l := l) e
  obtain ⟨r,F,hr,hF,he⟩ := hg.exists_translationSourceAreaLift_on_cover chart D hk hc.1 hint (t+1) hchart
  obtain ⟨M,C,hC,δ,hδ,hA,hM,-⟩ := exists_simonTranslationDivergenceVector_estimate D hs hl hc v hk hchart ξ hr F hF he
  obtain ⟨η,hη,hid⟩ := hg.exists_weakTranslationSource_eq_gramEuler hU h₀ hv D chart hk hl hc hchart e ξ hξ
    hr F hF he M hδ hA hM
  obtain ⟨K,hK,hZ⟩ := D.exists_mixedBounds_weakTranslationDivergenceInput hs e hchart
  let ε : ℝ≥0 := ⟨min δ η / K,(div_pos (lt_min hδ hη) hK).le⟩
  refine ⟨ε,div_pos (lt_min hδ hη) hK,?_⟩
  intro α R T hT i φ hφ hcomp hsupp w H
  let B := (T.mixedSeminorm α).toNNReal
  have hB : (B:ℝ≥0∞) = T.mixedSeminorm α := ENNReal.coe_toNNReal (hT.trans ENNReal.coe_lt_top).ne
  have hsmall : K*(B:ℝ) < min δ η := by
    rw [mul_comm]
    apply (lt_div_iff₀ hK).mp
    exact_mod_cast (ENNReal.coe_lt_coe.mp (hB.trans_lt hT) : B < ε)
  let Z := D.weakTranslationDivergenceInput hs e hchart T.height T.center T.label
  obtain ⟨hz,-⟩ := hZ α R B 0 (fun _ => T.height) (fun _ => T.center) (fun _ => T.label)
    (fun _ => T.angularGradient) (fun _ => T.mixedHessian) (fun _ => T.angularHessian)
    (fun _ => hB.ge) (show T.mixedDifference T α ≤ (0:ℝ≥0∞) by rw [T.mixedDifference_self])
    (fun _ => T.contDiffOn_center) (fun _ => T.contDiffOn_label) (fun _ => T.contDiffOn_divided)
  have hbound {p} (hp : p ∈ cylinder n R) : ‖(Z p).1‖ < min δ η :=
    (norm_fst_le (Z p)).trans_lt ((norm_le_of_tripleHolder hp (mul_nonneg hK.le B.2) (hz true)).trans_lt hsmall)
  let Ω := cylinder n R
  have hop : IsOpen Ω := isOpen_Ioo.prod isOpen_ball
  have hu := D.contDiffOn_weakTranslationDivergenceJetInput hs e hchart T.height T.center T.label
    T.contDiffOn_center T.contDiffOn_label T.contDiffOn_divided
  have hd p (hp : p ∈ Ω) j := D.weakTranslationDivergenceInput_derivative hs e hchart T.height T.center T.label hp
    (T.contDiffOn_center.contDiffAt (hop.mem_nhds hp)) (T.contDiffOn_label.contDiffAt (hop.mem_nhds hp))
    T.contDiffOn_divided j
  have hrp p (hp : p ∈ Ω) := T.represents_weakTranslationJetInput hs D e hchart ξ hξ hp
  have hi := simonTranslationDivergenceGram_weak D v hk hs hl hc hchart ξ M (fun j a => (hA j a).1)
    hop (fun p hp => hp.1.1) (fun p => (Z p).1) (fun p => (Z p).2) hu
    (fun p hp => (hbound hp).trans_le (min_le_left _ _)) (fun p hp j => (hd p hp j).2)
    (fun p hp j a => hM j a _ ((hbound hp).trans_le (min_le_left _ _)) (fun b y hy => (hrp p hp b y hy).1))
    i φ hφ hcomp hsupp
  apply Eq.trans _ (hi.trans _)
  · apply setIntegral_congr_fun hop.measurableSet
    intro p hp
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg (fun c => dirDeriv (coordDir n j) φ p * (p.1^(k-1) * c))
    exact simonTranslationTaylorMoment_congr D v hk j w (fun a x hx => (hrp p hp a x hx).2.symm)
  · apply setIntegral_congr_fun hop.measurableSet
    intro p hp
    apply congrArg (fun z => φ p * (p.1^(k-2) * ⟪w,simonTranslationGramOperator A hs z⟫_ℝ))
    exact (hid T (fun q hq => (hbound hq).trans_le (min_le_right _ _)) p hp).symm

end
end Schauder.Analyticity
