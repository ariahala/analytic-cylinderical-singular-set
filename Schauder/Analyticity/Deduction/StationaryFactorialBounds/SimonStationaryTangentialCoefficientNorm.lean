import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialRadii
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialTrialNorm
import Schauder.Analyticity.Deduction.SpineTraces.LowModeTangentialTraceBounds

/-! # Coordinate-word coefficients in the eight-term Schauder norm -/

namespace Schauder.Analyticity
open Set
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxRecDepth 1800
set_option maxHeartbeats 1400000

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

def stationaryArgumentsNorm (α : ℝ≥0) (R : ℝ) (x : Point n → SimonMixedArguments A k n s) : ℝ≥0∞ :=
  cylHolder α R (fun p => (x p).1.1.1) + cylHolder α R (fun p => (x p).1.1.2) +
    cylHolder α R (fun p => (x p).1.2.1) + cylHolder α R (fun p => (x p).1.2.2) +
    cylHolder α R (fun p => (x p).2.1.1) + cylHolder α R (fun p => (x p).2.1.2) +
    cylHolder α R (fun p => (x p).2.2.1) + cylHolder α R (fun p => (x p).2.2.2)

theorem stationaryArgumentsNorm_congr (α : ℝ≥0) (R : ℝ)
    {x y : Point n → SimonMixedArguments A k n s} (he : EqOn x y (cylinder n R)) :
    stationaryArgumentsNorm α R x = stationaryArgumentsNorm α R y := by
  have eq {E : Type} [NormedAddCommGroup E] (f : SimonMixedArguments A k n s → E) :
      cylHolder α R (fun p => f (x p)) = cylHolder α R (fun p => f (y p)) :=
    cylHolder_congr α R (fun p hp => congrArg f (he hp))
  unfold stationaryArgumentsNorm
  rw [eq (fun w => w.1.1.1),eq (fun w => w.1.1.2),eq (fun w => w.1.2.1),eq (fun w => w.1.2.2),
    eq (fun w => w.2.1.1),eq (fun w => w.2.1.2),eq (fun w => w.2.2.1),eq (fun w => w.2.2.2)]

theorem SimonWeakTranslationTrial.mixedSeminorm_eq_argumentsNorm {R : ℝ} (T : SimonWeakTranslationTrial A k n s R)
    (α : ℝ≥0) : T.mixedSeminorm α = stationaryArgumentsNorm α R T.mixedArguments := by
  simp only [mixedSeminorm,cylMinimalXOn,cylScaledHolderOn_one_cylinder,stationaryArgumentsNorm,mixedArguments,divided]

/-- The maximum of the eight-term norm over all order-p coordinate words.
The field on which differentiation acts is the actual mixed argument of T. -/
def SimonWeakTranslationTrial.tangentialCoefficient {b : ℝ} (T : SimonWeakTranslationTrial A k n s b)
    (α : ℝ≥0) (p : ℕ) (R : ℝ) : ℝ≥0∞ :=
  ⨆ j : Fin p → Fin n, stationaryArgumentsNorm α R (cylinderTangentialCoordinateDeriv p j T.mixedArguments)

theorem SimonWeakTranslationTrial.tangentialCoefficient_mono {b r R : ℝ}
    (T : SimonWeakTranslationTrial A k n s b) (α : ℝ≥0) (p : ℕ) (hr : r ≤ R) :
    T.tangentialCoefficient α p r ≤ T.tangentialCoefficient α p R := by
  apply iSup_mono
  intro j
  unfold stationaryArgumentsNorm
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (cylHolder_mono_radius α hr _) (cylHolder_mono_radius α hr _)) (cylHolder_mono_radius α hr _)) (cylHolder_mono_radius α hr _)) (cylHolder_mono_radius α hr _)) (cylHolder_mono_radius α hr _)) (cylHolder_mono_radius α hr _)) (cylHolder_mono_radius α hr _)

theorem SimonWeakTranslationTrial.tangentialCoefficient_zero_le_mixedSeminorm {b R : ℝ}
    (T : SimonWeakTranslationTrial A k n s b) (α : ℝ≥0) (hR : R ≤ b) :
    T.tangentialCoefficient α 0 R ≤ T.mixedSeminorm α := by
  apply iSup_le
  intro j
  exact ((T.restrictTrial hR).mixedSeminorm_eq_argumentsNorm α).symm.trans_le
    (T.mixedSeminorm_restrictTrial_le hR α)

end
end Schauder.Analyticity
