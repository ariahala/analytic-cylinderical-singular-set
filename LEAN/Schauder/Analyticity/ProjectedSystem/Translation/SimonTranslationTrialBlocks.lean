import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTrialNorm
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationTensorLinear

/-! # The canonical angular blocks of a smooth translation trial -/

namespace Schauder.Analyticity.SimonTranslationTrial

open Filter MeasureTheory Set
open scoped ContDiff

noncomputable section

open private angularChartEquations_iff AngularChartEquations.smul_sub from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationTensorLinear
open private scalarJetCLM tensorValueCLM axialMixedCoefficient
  from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionTensor

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {R : ℝ}

/-- The canonical Sobolev height represents the trial's original smooth angular section. -/
theorem sobolevHeight_eq_smoothLinkSobolev (T : SimonTranslationTrial A hs k n R) (s : ℕ)
    {p : Point n} (hp : p ∈ cylinder n R) :
    T.sobolevHeight s p = smoothLinkSobolev A hs s (T.heightSection p) := by
  obtain ⟨χ,_,hQ,_,hχ,_⟩ := T.exists_representatives s 0 hp
  have he := smoothLinkSobolev_linear_combination A hs s χ χ (T.heightSection p) p.1 0 (by
    intro θ
    rw [zero_smul,add_zero]
    apply Subtype.ext
    change ((T.heightSection p).val θ).val = p.1 • (χ.val θ).val
    rw [T.heightSection_eq p hp θ,hχ θ,smul_inv_smul₀ hp.1.1.ne'])
  simpa only [sobolevHeight,hQ,zero_smul,add_zero] using he.symm

/-- Realization at every angular order preserves the prescribed high projection. -/
theorem sobolevHeight_high (T : SimonTranslationTrial A hs k n R) (s : ℕ)
    {p : Point n} (hp : p ∈ cylinder n R) : is_high_link_section A k (T.sobolevHeight s p) := by
  rw [T.sobolevHeight_eq_smoothLinkSobolev s hp]
  simpa only [is_high_link_section,lowerLinkJet_smoothLinkSobolev] using T.high p hp

/-- The canonical gradient, mixed Hessian and angular Hessian used in the trial seminorm
represent the covariant cone derivatives in every chart on the positive cylinder. -/
theorem has_cone_angular_blocks (T : SimonTranslationTrial A hs k n R) (hs₂ : 2 ≤ s)
    {p : Point n} (hp : p ∈ cylinder n R) :
    Schauder.has_cone_angular_blocks A hs₂ (T.sobolevHeight s) (fun x => x.1⁻¹ • T.sobolevHeight s x) p
      (T.angularGradient s p) (T.mixedHessian s p) (T.angularHessian s p) := by
  let z := T.sobolevHeight s
  let q (x : Point n) := x.1⁻¹ • z x
  have h₁ : 1 ≤ s := by omega
  have hQ (b : ℕ) : lowerLinkSobolevCLM A (Nat.le_add_right s b) (T.lift (s+b) p) = q p :=
    T.lower_lift_eq_divided_sobolevHeight _ hp
  have hG (j : Fin (n+1)) : lowerLinkSobolevCLM A (Nat.le_succ s) (T.weightedGradient (s+1) p j) =
      rCylGradient q p j := T.lower_weightedGradient_eq_rCylGradient _ hp j
  have hgrad := (cylinder_jets_eq_of_radial_smul (z := z) (q := q) (isOpen_Ioo.prod Metric.isOpen_ball)
    ((T.smooth_divided_sobolevHeight s).of_le (by simp))
    (fun y (hy : y ∈ cylinder n R) => (smul_inv_smul₀ hy.1.1.ne' (z y)).symm) hp).1
  have hgradj (j : Fin (n+1)) : dirDeriv (coordDir n j) z p =
      rCylGradient q p j + (if j = 0 then q p else 0) := by
    change cylGradient z p j = _
    simpa only [PiLp.add_apply,radialArrayCLM_apply] using
      congrArg (fun a : PiLp 2 (fun _ : Fin (n+1) => LinkSobolev A s) => a j) hgrad
  apply (angularChartEquations_iff A hs hs₂ z q p _ _ _).mp
  intro i
  refine ⟨fun a => ?_,fun j a => ?_,fun a => ?_⟩
  · apply congrArg
    change linkJetComponent A (T.lift (s+1) p) 1 (by omega) i a =
      linkJetComponent A (q p) 1 h₁ i a
    rw [← hQ 1]
    rfl
  · apply congrArg
    let J := scalarJetCLM A h₁ i a
    change J (lowerLinkSobolevCLM A (Nat.le_succ s) (T.weightedGradient (s+1) p j)) =
      J (dirDeriv (coordDir n j) z p) - axialMixedCoefficient j • J (q p)
    rw [hG j,hgradj j,map_add]
    by_cases hj : j = 0 <;> simp only [axialMixedCoefficient,hj,ite_true,ite_false,one_smul,
      zero_smul,map_zero,add_zero,sub_zero,add_sub_cancel_right]
  · apply congrArg
    change linkJetComponent A (T.lift (s+2) p) 2 (by omega) i a + _ =
      linkJetComponent A (q p) 2 hs₂ i a + _
    rw [← hQ 2]
    rfl

/-- Subtracting the canonical blocks gives the covariant angular blocks of the
difference of the two trial heights in the mixed difference seminorm. -/
theorem sub_has_cone_angular_blocks (T S : SimonTranslationTrial A hs k n R) (hs₂ : 2 ≤ s)
    {p : Point n} (hp : p ∈ cylinder n R) :
    let z := T.sobolevHeight s - S.sobolevHeight s
    Schauder.has_cone_angular_blocks A hs₂ z (fun x => x.1⁻¹ • z x) p
      (T.angularGradient s p - S.angularGradient s p)
      (T.mixedHessian s p - S.mixedHessian s p) (T.angularHessian s p - S.angularHessian s p) := by
  intro z
  have hopen : IsOpen (cylinder n R) := isOpen_Ioo.prod Metric.isOpen_ball
  have hd (V : SimonTranslationTrial A hs k n R) : DifferentiableAt ℝ (V.sobolevHeight s) p :=
    ((V.smooth_sobolevHeight s).contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp)
  have hD (e : Point n) : dirDeriv e z p = dirDeriv e (T.sobolevHeight s) p -
      dirDeriv e (S.sobolevHeight s) p := by
    change fderiv ℝ (T.sobolevHeight s - S.sobolevHeight s) p e = _
    rw [fderiv_sub (hd T) (hd S)]
    rfl
  apply (angularChartEquations_iff A hs hs₂ z _ p _ _ _).mp
  have h (V : SimonTranslationTrial A hs k n R) :=
    (angularChartEquations_iff A hs hs₂ (V.sobolevHeight s)
      (fun x => x.1⁻¹ • V.sobolevHeight s x) p _ _ _).mpr (V.has_cone_angular_blocks hs₂ hp)
  have hcoords : ((fun j => dirDeriv (coordDir n j) (T.sobolevHeight s) p) -
      fun j => dirDeriv (coordDir n j) (S.sobolevHeight s) p) = fun j =>
      dirDeriv (coordDir n j) (T.sobolevHeight s) p - dirDeriv (coordDir n j) (S.sobolevHeight s) p := by
    funext j
    exact Pi.sub_apply _ _ j
  simpa only [hD,z,Pi.sub_apply,smul_sub,one_smul,hcoords] using
    AngularChartEquations.smul_sub A hs hs₂ (1 : ℝ) (h T) (h S)

end
end Schauder.Analyticity.SimonTranslationTrial
