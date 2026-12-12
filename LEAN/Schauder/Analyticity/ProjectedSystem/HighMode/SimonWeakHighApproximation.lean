import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationTrial
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationInputs
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighJacobi
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationHighDensity
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationFiniteTrial
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationSmoothInput

/-! # Simultaneous smooth approximation of weak high source jets -/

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

/-- Regard a smooth trial as a weak triple, retaining its original height,
translations, label and all three covariant derivative blocks. -/
def SimonTranslationTrial.toWeakMixed {t : ℕ} (T : SimonTranslationTrial A hs k n R) :
    SimonWeakTranslationTrial A k n t R where
  height := T.sobolevHeight t
  center := T.center
  label := T.label
  angularGradient := T.angularGradient t
  mixedHessian := T.mixedHessian t
  angularHessian := T.angularHessian t
  high := fun _ hp => T.sobolevHeight_high t hp
  weakHeight := by
    let : CompleteSpace (LinkSobolev A t) := isClosed_closure.completeSpace_coe
    exact hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr ((T.smooth_sobolevHeight t).of_le (by simp))
  weakCenter := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr (T.smoothCenter.of_le (by simp))
  weakLabel := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr (T.smoothLabel.of_le (by simp))
  blocks := fun h₂ _ hp => T.has_cone_angular_blocks h₂ hp

/-- At a fixed positive radius a single sequence of smooth high trials
approximates the low coefficients and all base derivatives of the height
through order two in the original angular Sobolev topology. Its model
Jacobi vectors converge strongly in the geometric order-zero space. -/
theorem SimonWeakTranslationTrial.exists_tendsto_smooth_high_data
    (T : SimonWeakTranslationTrial A k n (s+3) R)
    {p : Point n} (hp : p ∈ cylinder n R) :
    ∃ S : ℕ → SimonTranslationTrial A hs k n R,
      Tendsto (fun j => weakTranslationFields ((S j).sobolevHeight (s+3)) (S j).center (S j).label p)
        atTop (𝓝 (weakTranslationFields T.height T.center T.label p)) ∧
      Tendsto (fun j => simonScaledHighJacobi A hs k (S j).heightSection p) atTop
        (𝓝 (simonWeakScaledHighJacobi A hs (by omega) k T.height p)) := by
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
  let V (c : I → LinkSobolev A (s+3)) := weakTranslationFields (simonBaseTaylorSum p c) a b p
  have hV : Continuous V := by
    have h := continuous_weightedTaylorHeight (E := LinkSobolev A (s+3)) p
    have hv := (continuous_simonBaseTaylorSum_twoJet (E := LinkSobolev A (s+3)) p (radialDir n) (radialDir n)).1
    exact continuous_const.prodMk ((continuous_const.prodMk (continuous_const.prodMk h.1)).prodMk
      ((hv.const_smul p.1⁻¹).prodMk h.2))
  have heq : V z = weakTranslationFields T.height T.center T.label p := by
    unfold V weakTranslationFields weakTranslationDivided rCylGradient rSqCylHessian
    simp only [a,b,z,ha.2.1,ha.2.2.1,hb.1,hb.2.1,hb.2.2.1,
      hheight.1,hheight.2.1,hheight.2.2.1]
  let c (r : ℕ) (j : I) := smoothLinkSobolev A hs (s+3) (u r j)
  have hnear (r) : (S r).sobolevHeight (s+3) =ᶠ[𝓝 p] simonBaseTaylorSum p (c r) := by
    filter_upwards [hop.mem_nhds hp] with y hy
    exact hSh r (s+3) y hy
  refine ⟨S,?_,?_⟩
  · rw [← heq]
    apply (hV.continuousAt.tendsto.comp htu).congr' (Eventually.of_forall ?_)
    intro r
    obtain ⟨hval,hgrad,hhess⟩ := cubeJet_germ (hnear r)
    change weakTranslationFields (simonBaseTaylorSum p (c r)) a b p = _
    simp only [weakTranslationFields,weakTranslationDivided,hval,hgrad,hhess,hSa,hSb]
  · let j (c' : I → LinkSobolev A (s+3)) :=
      simonWeakScaledHighJacobi A hs (by omega) k (simonBaseTaylorSum p c') p
    have hj : Continuous j := continuous_simonWeakScaledHighJacobi_taylor A hs _ p
    rw [← simonWeakScaledHighJacobi_taylor A hs (by omega) hh]
    apply (hj.continuousAt.tendsto.comp htu).congr' (Eventually.of_forall ?_)
    intro r
    exact (simonWeakScaledHighJacobi_congr_germ A hs _ (hnear r).symm).trans
      (simonWeakScaledHighJacobi_smooth A hs _ (S r) hp)

end
end Schauder.Analyticity
