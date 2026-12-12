import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationTrial
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationInputs
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationAffineTaylor
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationHighDensity
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationFiniteTrial
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationSmoothInput

/-! # Smooth approximation of a single weak translation two-jet -/

namespace Schauder.Analyticity
open BesselPotentialSpace Filter Metric Module Set
open scoped BesselPotentialSpace ContDiff Topology
noncomputable section

variable {l d k n s b₀ : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖=1} {R : ℝ}

open private weakTranslationDivided from Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationInputCore
open private weakTranslationFields weakTranslationInputCLM weakTranslationDivergenceInput_eq_clm
  from Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationInputs

set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2300000

open private taylorSum_cylinder_jets cubeJet_germ continuous_weightedTaylorHeight
  from Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationAffineTaylor

/-- At one positive-radius point the physical trial arrays approximate the
full weak two-jet. The translation operator agrees exactly at that point.
Only the finitely many angular coefficients of the base Taylor polynomial
are approximated, in the angular Sobolev space. -/
theorem SimonWeakTranslationTrial.exists_tendsto_smooth_translation_jets
    (T : SimonWeakTranslationTrial A k n (s+3) R) (D : AnnularChartCover A)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ))
    {p : Point n} (hp : p ∈ cylinder n R) :
    ∃ S : ℕ → SimonTranslationTrial A hs k n R,
      Tendsto (fun b => ((S b).jetInput D e hm p,(S b).baseInput D e hm p)) atTop
        (𝓝 (D.weakTranslationDivergenceInput hs e hm T.height T.center T.label p)) ∧
      ∀ b, translationOp k (S b).center p = translationOp k T.center p := by
  let I := SimonBaseTaylorIndex n
  let z := simonBaseTaylorCoefficients T.height p
  let a := simonBaseTaylorSum p (simonBaseTaylorCoefficients T.center p)
  let b := simonBaseTaylorSum p (simonBaseTaylorCoefficients T.label p)
  have hop : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  have hh := T.contDiffOn_height.contDiffAt (hop.mem_nhds hp)
  have ha := taylorSum_cylinder_jets (k := k) (T.contDiffOn_center.contDiffAt (hop.mem_nhds hp))
  have hb := taylorSum_cylinder_jets (k := k) (T.contDiffOn_label.contDiffAt (hop.mem_nhds hp))
  have hheight := taylorSum_cylinder_jets (k := k) hh
  have hz (i : I) : is_high_link_section A k (z i) := by
    obtain ⟨hd,h₂⟩ := high_base_jets_of_high hs hop T.high T.contDiffOn_height hp
    rcases i with _ | (j | ij)
    · exact T.high p hp
    · exact hd _
    · change is_high_link_section A k (fderiv ℝ (fderiv ℝ T.height) p _ _)
      rw [← simonBaseTaylor_second hh]
      exact h₂ _ _
  obtain ⟨u,hu,htu⟩ := exists_tendsto_smooth_high_family hs z hz
  choose S hSa hSb hSh using fun r =>
    exists_simonTranslationTrial_finset (R := R) hs a b (simonBaseTaylorMonomial p) (u r)
      (contDiff_simonBaseTaylorSum _ _).contDiffOn (contDiff_simonBaseTaylorSum _ _).contDiffOn
      (fun i => (contDiff_simonBaseTaylorMonomial p i).contDiffOn) (hu r)
  refine ⟨S,?_,fun r => (congrArg (fun f => translationOp k f p) (hSa r)).trans ha.2.2.2⟩
  let V (c : I → LinkSobolev A (s+3)) := weakTranslationFields (simonBaseTaylorSum p c) a b p
  have hV : Continuous V := by
    have h := continuous_weightedTaylorHeight (E := LinkSobolev A (s+3)) p
    have hv := (continuous_simonBaseTaylorSum_twoJet (E := LinkSobolev A (s+3)) p (radialDir n) (radialDir n)).1
    exact continuous_const.prodMk ((continuous_const.prodMk (continuous_const.prodMk h.1)).prodMk
      ((hv.const_smul p.1⁻¹).prodMk h.2))
  let L := weakTranslationInputCLM D hs e hm
  have hlim := (L.continuous.comp hV).continuousAt.tendsto.comp htu
  have heq : V z = weakTranslationFields T.height T.center T.label p := by
    unfold V weakTranslationFields weakTranslationDivided rCylGradient rSqCylHessian
    simp only [a,b,z,ha.2.1,ha.2.2.1,hb.1,hb.2.1,hb.2.2.1,
      hheight.1,hheight.2.1,hheight.2.2.1]
  rw [weakTranslationDivergenceInput_eq_clm D hs e hm _ _ _ hp T.contDiffOn_divided,← heq]
  apply hlim.congr'
  apply Filter.Eventually.of_forall
  intro r
  let S' := S r
  change L (V (fun j => smoothLinkSobolev A hs (s+3) (u r j))) = (S'.jetInput D e hm p,S'.baseInput D e hm p)
  rw [← S'.weakTranslationDivergenceInput_eq D e hm hp,
    weakTranslationDivergenceInput_eq_clm D hs e hm _ _ _ hp
      ((S'.smooth_divided_sobolevHeight _).of_le (by simp))]
  apply congrArg L
  let g := simonBaseTaylorSum p (fun j => smoothLinkSobolev A hs (s+3) (u r j))
  have hnear : S'.sobolevHeight (s+3) =ᶠ[𝓝 p] g := by
    filter_upwards [hop.mem_nhds hp] with y hy
    exact hSh r (s+3) y hy
  obtain ⟨hval,hgrad,hhess⟩ := cubeJet_germ hnear
  change weakTranslationFields g a b p = weakTranslationFields (S'.sobolevHeight (s+3)) S'.center S'.label p
  simp only [weakTranslationFields,weakTranslationDivided,hval,hgrad,hhess,show S'.center = a from hSa r,
    show S'.label = b from hSb r]

end
end Schauder.Analyticity
