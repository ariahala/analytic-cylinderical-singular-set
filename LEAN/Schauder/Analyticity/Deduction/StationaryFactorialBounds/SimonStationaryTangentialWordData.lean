import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialCanonical
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialCoefficientNorm
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedRange
import Schauder.Analyticity.Deduction.SpineTraces.LowModeTangentialTraceBounds

/-! # Coordinate derivatives of a stationary weak trial -/

namespace Schauder.Analyticity
open Set
open scoped ENNReal NNReal ContDiff
noncomputable section
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000
set_option maxHeartbeats 1800000

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {b : ℝ}
local instance stationaryWordDataArgumentGroup (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedAddCommGroup (SimonMixedArguments A k n s) := inferInstance
local instance stationaryWordDataArgumentSpace (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedSpace ℝ (SimonMixedArguments A k n s) := inferInstance

/-- A coordinate derivative of the original fields on one interior cylinder,
with the differentiated stationary equations and the finite lower-order
norms needed for the next step. -/
structure StationaryTangentialWord (T : SimonWeakTranslationTrial A k n s b)
    (f : Point n → SimonMixedSourceRange A k s) (α : ℝ≥0) (m : ℕ) (j : Fin m → Fin n) (S : ℝ) where
  trial : SimonWeakTranslationTrial A k n s S
  canonical : trial.HasCanonicalAngular
  height_eq : trial.height = cylinderTangentialCoordinateDeriv m j T.height
  center_eq : trial.center = cylinderTangentialCoordinateDeriv m j T.center
  label_eq : trial.label = cylinderTangentialCoordinateDeriv m j T.label
  arguments_eq : EqOn trial.mixedArguments (cylinderTangentialCoordinateDeriv m j T.mixedArguments) (cylinder n S)
  equation : let f' := cylinderTangentialCoordinateDeriv m j f
    MinimalLinearSystemOn A k S trial.height (fun p => (f' p).1.val) trial.center (fun p => (f' p).2.1)
      trial.label (fun p => (f' p).2.2)
  finite_X : trial.mixedSeminorm α < ⊤
  finite_Y : let f' := cylinderTangentialCoordinateDeriv m j f
    cylMinimalYOn A k α 1 (cylinder n S) (fun p => (f' p).1.val)
      (fun p => (f' p).2.1) (fun p => (f' p).2.2) < ⊤

/-- Bound on the source of a word's differentiated equation at signed steps. -/
def HasWordSourceDifferenceBound {T : SimonWeakTranslationTrial A k n s b}
    {f : Point n → SimonMixedSourceRange A k s} {α : ℝ≥0} {m : ℕ} {j : Fin m → Fin n} {S : ℝ}
    (W : StationaryTangentialWord T f α m j S) (μ L : ℝ) : Prop :=
  ∀ (i : Fin n) (t : ℝ), 0 < |t| → ∀ I : ℝ, ‖t • (EuclideanSpace.single i 1 : Vec n)‖ + I ≤ S →
    let e : Vec n := EuclideanSpace.single i 1
    let f' := cylinderTangentialCoordinateDeriv m j f
    cylMinimalYOn A k α 1 (cylinder n I)
      (tangentialDiffQuot t e (fun p => (f' p).1.val)) (tangentialDiffQuot t e (fun p => (f' p).2.1))
      (tangentialDiffQuot t e (fun p => (f' p).2.2)) ≤
      ENNReal.ofReal μ * W.trial.differenceNorm α t e I + ENNReal.ofReal L

theorem StationaryTangentialWord.norm_eq {b r : ℝ} {T : SimonWeakTranslationTrial A k n s b}
    {f : Point n → SimonMixedSourceRange A k s} {α : ℝ≥0} {o : ℕ} {j : Fin o → Fin n}
    (W : StationaryTangentialWord T f α o j r) : W.trial.mixedSeminorm α =
      stationaryArgumentsNorm α r (cylinderTangentialCoordinateDeriv o j T.mixedArguments) :=
  (W.trial.mixedSeminorm_eq_argumentsNorm α).trans (stationaryArgumentsNorm_congr α r W.arguments_eq)

end
end Schauder.Analyticity
