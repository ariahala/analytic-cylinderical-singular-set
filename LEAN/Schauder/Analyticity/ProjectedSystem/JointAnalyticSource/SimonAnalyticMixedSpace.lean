import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedArguments
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedSpaceTrial

/-! # The normed subspace of normalized mixed weak fields -/

namespace Schauder.Analyticity

open TauCeti
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 5
set_option maxRecDepth 1800
set_option maxHeartbeats 3000000

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {R : ℝ}

open private gradient_smul hessian_smul from Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedSpaceTrial
open private mixed_cylGradient_add mixed_weightedHessian_add from Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationMixedAdd
open private zero_gradient zero_hessian from Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTrialNorm

namespace SimonWeakTranslationTrial

theorem mixedArguments_zeroTrial (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (p : Point n) :
    (zeroTrial A hs k n s R).mixedArguments p = 0 := by
  simp only [mixedArguments, zeroTrial, divided, rCylGradient, rSqCylHessian, zero_gradient,
    zero_hessian, Pi.zero_apply, smul_zero]
  rfl

theorem mixedArguments_addTrial (T S : SimonWeakTranslationTrial A k n s R)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) {p : Point n} (hp : p ∈ cylinder n R) :
    (T.addTrial S hs).mixedArguments p = T.mixedArguments p + S.mixedArguments p := by
  have hn := (cylinderOpens n R).isOpen.mem_nhds hp
  have hH (V : SimonWeakTranslationTrial A k n s R) := V.contDiffOn_height.contDiffAt hn
  have hC (V : SimonWeakTranslationTrial A k n s R) := V.contDiffOn_center.contDiffAt hn
  have hL (V : SimonWeakTranslationTrial A k n s R) := V.contDiffOn_label.contDiffAt hn
  simp only [mixedArguments, addTrial, divided, rCylGradient, rSqCylHessian, Pi.add_apply,
    smul_add, mixed_cylGradient_add ((hH T).differentiableAt (by decide)) ((hH S).differentiableAt (by decide)),
    mixed_cylGradient_add ((hC T).differentiableAt (by decide)) ((hC S).differentiableAt (by decide)),
    mixed_cylGradient_add ((hL T).differentiableAt (by decide)) ((hL S).differentiableAt (by decide)),
    mixed_weightedHessian_add (hH T) (hH S), mixed_weightedHessian_add (hC T) (hC S),
    mixed_weightedHessian_add (hL T) (hL S)]
  rfl

theorem mixedArguments_smulTrial (T : SimonWeakTranslationTrial A k n s R)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (a : ℝ) (p : Point n) :
    (T.smulTrial hs a).mixedArguments p = a • T.mixedArguments p := by
  simp only [mixedArguments, smulTrial, divided, rCylGradient, rSqCylHessian, Pi.smul_apply,
    gradient_smul, hessian_smul, smul_comm p.1 a, smul_comm p.1⁻¹ a]
  rfl

end SimonWeakTranslationTrial

/-- The Hölder fields realized by the eight weighted arguments of actual weak
trials. Equality only tests the prescribed interior representatives. -/
def simonMixedSolutionSpace (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (k n s : ℕ) (α : ℝ≥0) (R : ℝ) :
    Submodule ℝ (HolderSpace α (JointCylinder n R) (SimonMixedArguments A k n s)) where
  carrier := {w | ∃ T : SimonWeakTranslationTrial A k n s R, ∀ p : JointCylinder n R,
    w p = T.mixedArguments p.point}
  zero_mem' := ⟨SimonWeakTranslationTrial.zeroTrial A hs k n s R, fun p =>
    (SimonWeakTranslationTrial.mixedArguments_zeroTrial hs p.point).symm⟩
  add_mem' := by
    rintro w z ⟨T,hT⟩ ⟨S,hS⟩
    exact ⟨T.addTrial S hs, fun p => (congrArg₂ (· + ·) (hT p) (hS p)).trans
      (T.mixedArguments_addTrial S hs p.property).symm⟩
  smul_mem' := by
    rintro a w ⟨T,hT⟩
    exact ⟨T.smulTrial hs a, fun p => (congrArg (a • ·) (hT p)).trans
      (T.mixedArguments_smulTrial hs a p.point).symm⟩

theorem mem_simonMixedSolutionSpace_iff (hs : ∀ θ : Γ, ‖θ.val‖ = 1) {α : ℝ≥0}
    (w : HolderSpace α (JointCylinder n R) (SimonMixedArguments A k n s)) :
    w ∈ simonMixedSolutionSpace A hs k n s α R ↔
      ∃ T : SimonWeakTranslationTrial A k n s R, ∀ p : JointCylinder n R,
        w p = T.mixedArguments p.point := Iff.rfl

/-- Every trial of finite mixed seminorm supplies an element of the solution
subspace with its canonical Hölder representative. -/
theorem SimonWeakTranslationTrial.holderArguments_mem (T : SimonWeakTranslationTrial A k n s R)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) {α : ℝ≥0} (hα : 0 < α) (hT : T.mixedSeminorm α < ⊤) :
    T.holderArguments hα hT ∈ simonMixedSolutionSpace A hs k n s α R :=
  ⟨T, (T.holderArguments_spec hα hT).1⟩

end
end Schauder.Analyticity
