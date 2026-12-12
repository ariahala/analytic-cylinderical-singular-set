import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationTrial
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationMixedAdd

/-! # Linear operations on mixed weak trials -/

namespace Schauder.Analyticity

open Filter TauCeti
open scoped ContDiff Topology

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {R : ℝ}

private def highKernel (A : LinkAtlas l Γ) (k s : ℕ) : Submodule ℝ (LinkSobolev A s) :=
  let low := (Submodule.span ℝ
    (linkTranslationJets A ∪ linkEigenJets A ((k : ℝ) - 1))).topologicalClosure
  let : CompleteSpace low :=
    (isClosed_closure : IsClosed (low : Set (LinkJetL2 A 0))).completeSpace_coe
  (low.starProjection.comp ((linkSobolevSubspace A 0).subtypeL.comp
    (lowerLinkSobolevCLM A (Nat.zero_le s)))).ker

private theorem high_iff {z : LinkSobolev A s} : is_high_link_section A k z ↔ z ∈ highKernel A k s := by
  unfold highKernel
  rw [LinearMap.mem_ker]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    lowerLinkSobolevCLM_val]
  exact sub_eq_self

open private AngularChartEquations angularChartEquations_iff AngularChartEquations.smul_sub
  from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationTensorLinear

private theorem zero_chart (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hs₂ : 2 ≤ s) :
    AngularChartEquations (n := n) A hs hs₂ 0 0 0 0 0 0 := by
  intro i
  simp [PiLp.zero_apply]

private theorem dir_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (u : Point n → E) (v : Point n) : dirDeriv v (a • u) = a • dirDeriv v u := by
  funext p
  change fderiv ℝ (a • u) p v = a • fderiv ℝ u p v
  rw [fderiv_const_smul_field]
  rfl

namespace SimonWeakTranslationTrial

local instance : CompleteSpace (LinkSobolev A s) := isClosed_closure.completeSpace_coe

/-- The zero weak trial has vanishing angular witnesses at every Sobolev order. -/
def zeroTrial (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (k n s : ℕ) (R : ℝ) :
    SimonWeakTranslationTrial A k n s R where
  height := 0
  center := 0
  label := 0
  angularGradient := 0
  mixedHessian := 0
  angularHessian := 0
  high _ _ := high_iff.mpr ((highKernel A k s).zero_mem)
  weakHeight := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr contDiffOn_const
  weakCenter := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr contDiffOn_const
  weakLabel := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr contDiffOn_const
  blocks hs₂ p _ := by
    apply (angularChartEquations_iff A hs hs₂ _ _ p _ _ _).mp
    simpa [dirDeriv, Pi.zero_def] using zero_chart (n := n) (A := A) hs hs₂

/-- Add weak trials and their angular Sobolev witnesses componentwise. -/
def addTrial (T S : SimonWeakTranslationTrial A k n s R) (hs : ∀ θ : Γ, ‖θ.val‖ = 1) :
    SimonWeakTranslationTrial A k n s R where
  height := T.height + S.height
  center := T.center + S.center
  label := T.label + S.label
  angularGradient := T.angularGradient + S.angularGradient
  mixedHessian := T.mixedHessian + S.mixedHessian
  angularHessian := T.angularHessian + S.angularHessian
  high p hp := high_iff.mpr ((highKernel A k s).add_mem
    (high_iff.mp (T.high p hp)) (high_iff.mp (S.high p hp)))
  weakHeight := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr (T.contDiffOn_height.add S.contDiffOn_height)
  weakCenter := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr (T.contDiffOn_center.add S.contDiffOn_center)
  weakLabel := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr (T.contDiffOn_label.add S.contDiffOn_label)
  blocks hs₂ p hp := by
    have hopen := (cylinderOpens n R).isOpen.mem_nhds hp
    simpa only [Pi.add_def, smul_add] using has_cone_angular_blocks_add A hs hs₂
      ((T.contDiffOn_height.contDiffAt hopen).differentiableAt (by decide))
      ((S.contDiffOn_height.contDiffAt hopen).differentiableAt (by decide))
      (T.blocks hs₂ p hp) (S.blocks hs₂ p hp)

/-- Real scaling acts on every physical field of a weak trial. -/
def smulTrial (T : SimonWeakTranslationTrial A k n s R) (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (a : ℝ) :
    SimonWeakTranslationTrial A k n s R where
  height := a • T.height
  center := a • T.center
  label := a • T.label
  angularGradient := a • T.angularGradient
  mixedHessian := a • T.mixedHessian
  angularHessian := a • T.angularHessian
  high p hp := high_iff.mpr ((highKernel A k s).smul_mem a (high_iff.mp (T.high p hp)))
  weakHeight := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr (T.contDiffOn_height.const_smul a)
  weakCenter := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr (T.contDiffOn_center.const_smul a)
  weakLabel := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr (T.contDiffOn_label.const_smul a)
  blocks hs₂ p hp := by
    apply (angularChartEquations_iff A hs hs₂ _ _ p _ _ _).mp
    have h := (angularChartEquations_iff A hs hs₂ _ _ p _ _ _).mpr (T.blocks hs₂ p hp)
    have hcoords : a • (fun j => dirDeriv (coordDir n j) T.height p) =
        fun j => a • dirDeriv (coordDir n j) T.height p := Pi.smul_def _ _
    simpa only [dir_smul, sub_zero, Pi.smul_apply, hcoords, smul_comm p.1⁻¹ a] using
      AngularChartEquations.smul_sub A hs hs₂ a h (zero_chart hs hs₂)

end SimonWeakTranslationTrial

private theorem gradient_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (u : Point n → E) (p : Point n) : cylGradient (a • u) p = a • cylGradient u p := by
  apply PiLp.ext
  intro i
  exact congrFun (dir_smul a u (coordDir n i)) p

private theorem hessian_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (u : Point n → E) (p : Point n) : weightedHessian (a • u) p = a • weightedHessian u p := by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  change p.1 • dirDeriv _ (dirDeriv _ (a • u)) p = a • (p.1 • dirDeriv _ (dirDeriv _ u) p)
  simp only [dir_smul, Pi.smul_apply, smul_comm p.1 a]

end
end Schauder.Analyticity
