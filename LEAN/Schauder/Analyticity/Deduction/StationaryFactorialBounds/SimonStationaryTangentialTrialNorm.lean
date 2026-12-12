import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialTrial
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialMixedNormDilation

/-! # Mixed seminorm bounds for tangential translation and difference -/

namespace Schauder.Analyticity.SimonWeakTranslationTrial

open Set
open scoped ENNReal NNReal

noncomputable section

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxSynthPendingDepth 5
set_option maxRecDepth 1800
set_option maxHeartbeats 2000000

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {R S : ℝ}

private theorem mixedSeminorm_le_of_components (T : SimonWeakTranslationTrial A k n s R)
    (W : SimonWeakTranslationTrial A k n s S) (α : ℝ≥0) (C : ℝ≥0∞)
    (h : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (P : SimonMixedArguments A k n s → E),
      (∀ (b : ℝ) x y, P (b • (x - y)) = b • (P x - P y)) →
      cylHolder α R (P ∘ T.mixedArguments) ≤ C * cylHolder α S (P ∘ W.mixedArguments)) :
    T.mixedSeminorm α ≤ C * W.mixedSeminorm α := by
  simp only [mixedSeminorm, cylMinimalXOn, cylScaledHolderOn_one_cylinder, mul_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (h (fun x => x.1.1.1) (fun _ _ _ => rfl)) (h (fun x => x.1.1.2) (fun _ _ _ => rfl)))
    (h (fun x => x.1.2.1) (fun _ _ _ => rfl))) (h (fun x => x.1.2.2) (fun _ _ _ => rfl)))
    (h (fun x => x.2.1.1) (fun _ _ _ => rfl))) (h (fun x => x.2.1.2) (fun _ _ _ => rfl)))
    (h (fun x => x.2.2.1) (fun _ _ _ => rfl))) (h (fun x => x.2.2.2) (fun _ _ _ => rfl))

/-- Restricting the domain decreases the eight-term mixed seminorm. -/
theorem mixedSeminorm_restrictTrial_le (T : SimonWeakTranslationTrial A k n s S)
    (hRS : R ≤ S) (α : ℝ≥0) : (T.restrictTrial hRS).mixedSeminorm α ≤ T.mixedSeminorm α := by
  apply (mixedSeminorm_le_of_components _ T α 1 ?_).trans_eq (one_mul _)
  intro E _ _ P _
  rw [one_mul]
  exact cylHolder_mono_radius α hRS _

/-- Tangential translation is a contraction on every smaller cylinder on which it fits. -/
theorem mixedSeminorm_shiftTrial_le (T : SimonWeakTranslationTrial A k n s S)
    (a : Vec n) (hfit : ‖a‖ + R ≤ S) (α : ℝ≥0) :
    (T.shiftTrial a hfit).mixedSeminorm α ≤ T.mixedSeminorm α := by
  apply (mixedSeminorm_le_of_components _ T α 1 ?_).trans_eq (one_mul _)
  intro E _ _ P _
  rw [one_mul]
  refine (cylHolder_congr α R (v := (P ∘ T.mixedArguments) ∘ spineRescale a 1)
    (fun p hp => congrArg P (T.mixedArguments_shiftTrial a hfit hp))).trans_le ?_
  exact cylHolder_spineRescale_le_of_fit α zero_lt_one le_rfl a (by simpa only [one_mul] using hfit) _

private theorem holder_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ≥0) (R a : ℝ) (u : Point n → E) :
    cylHolder α R (a • u) = ENNReal.ofReal ‖a‖ * cylHolder α R u := by
  simp only [cylHolder, cylSup, Pi.smul_apply, ← smul_sub, norm_smul, mul_div_assoc,
    ENNReal.ofReal_mul (norm_nonneg a), mul_add, ENNReal.mul_iSup]

private theorem holder_quotient_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ≥0) (t : ℝ) (v : Vec n) (hfit : ‖t • v‖ + R ≤ S) (u : Point n → E) :
    cylHolder α R (tangentialDiffQuot t v u) ≤ ENNReal.ofReal (2 / |t|) * cylHolder α S u := by
  let f := u ∘ spineRescale (t • v) 1
  have hShift := cylHolder_spineRescale_le_of_fit α zero_lt_one le_rfl (t • v)
    (by simpa only [one_mul] using hfit) u
  have hRestr := cylHolder_mono_radius α ((le_add_of_nonneg_left (norm_nonneg _)).trans hfit) u
  have hNeg : cylHolder α R (-u) = cylHolder α R u := by
    simp only [cylHolder, cylSup, Pi.neg_apply, norm_neg, neg_sub_neg, norm_sub_rev]
  change cylHolder α R (t⁻¹ • (f - u)) ≤ _
  rw [holder_smul, sub_eq_add_neg, Real.norm_eq_abs, abs_inv]
  have h := (cylHolder_add_le α R f (-u)).trans (add_le_add hShift (hNeg.trans_le hRestr))
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [← two_mul, ← mul_assoc, div_eq_mul_inv, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, mul_comm (ENNReal.ofReal |t|⁻¹) 2]

/-- The terminal bound uses a single inverse step size independently of the Sobolev order. -/
theorem mixedSeminorm_diffQuotTrial_le (T : SimonWeakTranslationTrial A k n s S)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (t : ℝ) (v : Vec n) (hfit : ‖t • v‖ + R ≤ S) (α : ℝ≥0) :
    (T.diffQuotTrial hs t v hfit).mixedSeminorm α ≤ ENNReal.ofReal (2 / |t|) * T.mixedSeminorm α := by
  apply mixedSeminorm_le_of_components
  intro E _ _ P hP
  apply (cylHolder_congr α R (v := tangentialDiffQuot t v (P ∘ T.mixedArguments)) ?_).trans_le
    (holder_quotient_le α t v hfit _)
  intro p hp
  change P ((T.diffQuotTrial hs t v hfit).mixedArguments p) = _
  rw [T.mixedArguments_diffQuotTrial hs t v hfit hp]
  exact hP t⁻¹ _ _

theorem mixedSeminorm_diffQuotTrial_lt_top (T : SimonWeakTranslationTrial A k n s S)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (t : ℝ) (v : Vec n) (hfit : ‖t • v‖ + R ≤ S)
    {α : ℝ≥0} (hT : T.mixedSeminorm α < ⊤) : (T.diffQuotTrial hs t v hfit).mixedSeminorm α < ⊤ :=
  (T.mixedSeminorm_diffQuotTrial_le hs t v hfit α).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT)

end
end Schauder.Analyticity.SimonWeakTranslationTrial
