import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedSpace
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationAngularBlocks
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuotHigh
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationJets

/-! # Restriction and tangential differences of physical weak trials -/

namespace Schauder.Analyticity.SimonWeakTranslationTrial

open Set
open scoped ContDiff

noncomputable section

set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 5
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1800

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {R S : ℝ}

local instance stationaryTrialLinkComplete : CompleteSpace (LinkSobolev A s) := isClosed_closure.completeSpace_coe

private theorem cylinder_subset (hRS : R ≤ S) : cylinder n R ⊆ cylinder n S :=
  prod_mono (Ioo_subset_Ioo le_rfl hRS) (Metric.ball_subset_ball hRS)

private theorem shift_maps (a : Vec n) (hfit : ‖a‖ + R ≤ S) :
    MapsTo (spineRescale a 1) (cylinder n R) (cylinder n S) :=
  mapsTo_spineRescale_cylinder a zero_lt_one (by simpa only [one_mul] using hfit)

/-- Restriction preserves the field representatives and restricts both distributional derivatives. -/
def restrictTrial (T : SimonWeakTranslationTrial A k n s S) (hRS : R ≤ S) :
    SimonWeakTranslationTrial A k n s R where
  height := T.height
  center := T.center
  label := T.label
  angularGradient := T.angularGradient
  mixedHessian := T.mixedHessian
  angularHessian := T.angularHessian
  high p hp := T.high p (cylinder_subset hRS hp)
  weakHeight := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr (T.contDiffOn_height.mono (cylinder_subset hRS))
  weakCenter := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr (T.contDiffOn_center.mono (cylinder_subset hRS))
  weakLabel := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr (T.contDiffOn_label.mono (cylinder_subset hRS))
  blocks h p hp := T.blocks h p (cylinder_subset hRS hp)

theorem mixedArguments_restrictTrial (T : SimonWeakTranslationTrial A k n s S)
    (hRS : R ≤ S) (p : Point n) : (T.restrictTrial hRS).mixedArguments p = T.mixedArguments p := rfl

open private contDiff_spineShift from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuotOperators

/-- Translate the six physical fields to a cylinder whose translate fits inside the original. -/
def shiftTrial (T : SimonWeakTranslationTrial A k n s S) (a : Vec n) (hfit : ‖a‖ + R ≤ S) :
    SimonWeakTranslationTrial A k n s R where
  height := T.height ∘ spineRescale a 1
  center := T.center ∘ spineRescale a 1
  label := T.label ∘ spineRescale a 1
  angularGradient := T.angularGradient ∘ spineRescale a 1
  mixedHessian := T.mixedHessian ∘ spineRescale a 1
  angularHessian := T.angularHessian ∘ spineRescale a 1
  high _ hp := T.high _ (shift_maps a hfit hp)
  weakHeight := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr
    (T.contDiffOn_height.comp (contDiff_spineShift a).contDiffOn (shift_maps a hfit))
  weakCenter := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr
    (T.contDiffOn_center.comp (contDiff_spineShift a).contDiffOn (shift_maps a hfit))
  weakLabel := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr
    (T.contDiffOn_label.comp (contDiff_spineShift a).contDiffOn (shift_maps a hfit))
  blocks h p hp := by
    have hm := shift_maps a hfit hp
    have hd := (T.contDiffOn_height.contDiffAt ((cylinderOpens n S).isOpen.mem_nhds hm)).differentiableAt
      (by decide)
    have hr (x : Point n) : (spineRescale a 1 x).1 = x.1 := one_mul _
    simpa only [inv_one, one_smul, hr, Function.comp_def] using
      (has_cone_angular_blocks_spineRescale_iff A h a one_ne_zero hd _ _ _).mpr (T.blocks h _ hm)

set_option maxHeartbeats 1500000 in
theorem mixedArguments_shiftTrial (T : SimonWeakTranslationTrial A k n s S)
    (a : Vec n) (hfit : ‖a‖ + R ≤ S) {p : Point n} (hp : p ∈ cylinder n R) :
    (T.shiftTrial a hfit).mixedArguments p = T.mixedArguments (spineRescale a 1 p) := by
  have hn := (cylinderOpens n S).isOpen.mem_nhds (shift_maps a hfit hp)
  have jets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Point n → E}
      (hu : ContDiffOn ℝ 2 u (cylinder n S)) :
      cylGradient (u ∘ spineRescale a 1) p = cylGradient u (spineRescale a 1 p) ∧
        weightedHessian (u ∘ spineRescale a 1) p = weightedHessian u (spineRescale a 1 p) := by
    have h := hu.contDiffAt hn
    simpa only [inv_one, one_smul, Function.comp_def] using
      And.intro (cylGradient_spineRescale a one_ne_zero (h.differentiableAt (by decide)))
        (weightedHessian_spineRescale a one_ne_zero h)
  have hr : (spineRescale a 1 p).1 = p.1 := one_mul _
  simp only [mixedArguments, divided, shiftTrial, (jets T.contDiffOn_height).1,
    (jets T.contDiffOn_height).2, (jets T.contDiffOn_center).1, (jets T.contDiffOn_center).2,
    rCylGradient_spineRescale a one_ne_zero ((T.contDiffOn_label.contDiffAt hn).differentiableAt (by decide)),
    rSqCylHessian_spineRescale a one_ne_zero (T.contDiffOn_label.contDiffAt hn), hr, Function.comp_apply]

/-- The signed quotient of a trial, including the actual high-mode angular witnesses. -/
def diffQuotTrial (T : SimonWeakTranslationTrial A k n s S) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (t : ℝ) (v : Vec n) (hfit : ‖t • v‖ + R ≤ S) : SimonWeakTranslationTrial A k n s R where
  height := tangentialDiffQuot t v T.height
  center := tangentialDiffQuot t v T.center
  label := tangentialDiffQuot t v T.label
  angularGradient := tangentialDiffQuot t v T.angularGradient
  mixedHessian := tangentialDiffQuot t v T.mixedHessian
  angularHessian := tangentialDiffQuot t v T.angularHessian
  high := is_high_link_section_tangentialDiffQuot A k v hfit T.high
  weakHeight := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr
    (contDiffOn_tangentialDiffQuot t v hfit T.contDiffOn_height)
  weakCenter := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr
    (contDiffOn_tangentialDiffQuot t v hfit T.contDiffOn_center)
  weakLabel := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr
    (contDiffOn_tangentialDiffQuot t v hfit T.contDiffOn_label)
  blocks h p hp := by
    have ho := (cylinderOpens n S).isOpen
    have hm := shift_maps _ hfit hp
    have hb := cylinder_subset ((le_add_of_nonneg_left (norm_nonneg _)).trans hfit) hp
    have he := has_cone_angular_blocks_tangentialDiffQuot A hs h t v
      ((T.contDiffOn_height.contDiffAt (ho.mem_nhds hb)).differentiableAt (by decide))
      ((T.contDiffOn_height.contDiffAt (ho.mem_nhds hm)).differentiableAt (by decide))
      (T.blocks h p hb) (T.blocks h _ hm)
    have hq : tangentialDiffQuot t v (fun y => y.1⁻¹ • T.height y) =
        fun y => y.1⁻¹ • tangentialDiffQuot t v T.height y :=
      funext (tangentialDiffQuot_radial_smul t v (fun r => r⁻¹) T.height)
    exact hq ▸ he

set_option maxHeartbeats 2000000 in
theorem mixedArguments_diffQuotTrial (T : SimonWeakTranslationTrial A k n s S)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (t : ℝ) (v : Vec n) (hfit : ‖t • v‖ + R ≤ S)
    {p : Point n} (hp : p ∈ cylinder n R) :
    (T.diffQuotTrial hs t v hfit).mixedArguments p = tangentialDiffQuot t v T.mixedArguments p := by
  have hb := (cylinderOpens n S).isOpen.mem_nhds
    (cylinder_subset ((le_add_of_nonneg_left (norm_nonneg _)).trans hfit) hp)
  have hm := (cylinderOpens n S).isOpen.mem_nhds (shift_maps _ hfit hp)
  have hr : (spineRescale (t • v) 1 p).1 = p.1 := one_mul _
  simp only [mixedArguments, divided, diffQuotTrial,
    cylGradient_tangentialDiffQuot t v ((T.contDiffOn_height.contDiffAt hb).of_le (by decide))
      ((T.contDiffOn_height.contDiffAt hm).of_le (by decide)),
    cylGradient_tangentialDiffQuot t v ((T.contDiffOn_center.contDiffAt hb).of_le (by decide))
      ((T.contDiffOn_center.contDiffAt hm).of_le (by decide)),
    weightedHessian_tangentialDiffQuot t v (T.contDiffOn_height.contDiffAt hb) (T.contDiffOn_height.contDiffAt hm),
    weightedHessian_tangentialDiffQuot t v (T.contDiffOn_center.contDiffAt hb) (T.contDiffOn_center.contDiffAt hm),
    rCylGradient_tangentialDiffQuot t v ((T.contDiffOn_label.contDiffAt hb).of_le (by decide))
      ((T.contDiffOn_label.contDiffAt hm).of_le (by decide)),
    rSqCylHessian_tangentialDiffQuot t v (T.contDiffOn_label.contDiffAt hb) (T.contDiffOn_label.contDiffAt hm)]
  simp only [tangentialDiffQuot, mixedArguments, divided, hr, Prod.smul_mk, Prod.mk_sub_mk]
  rw [← smul_sub, smul_comm p.1⁻¹ t⁻¹]
  rfl

end
end Schauder.Analyticity.SimonWeakTranslationTrial
