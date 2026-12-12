import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedSource
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedNorms

/-! # The mixed source norm for cylinder Hölder fields -/

namespace Schauder.Analyticity
open TauCeti
open scoped ENNReal NNReal
noncomputable section

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxSynthPendingDepth 5
set_option maxRecDepth 2000
set_option maxHeartbeats 2400000
set_option cleanup.letToHave false

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0} {R : ℝ}

/-- A full-base representative of a source field. Only points of the open cylinder enter
the source norm or the physical equations. -/
def SimonMixedSourceSpace.cylinderValue (q : SimonMixedSourceSpace A k n s α R) (p : Point n) :
    SimonMixedSourceRange A k s := by
  classical
  exact if hp : p ∈ cylinder n R then q (JointCylinder.ofMem p hp) else 0

/-- The sum of the three Hölder norms appearing in the manuscript's source space. -/
def SimonMixedSourceSpace.mixedY (q : SimonMixedSourceSpace A k n s α R) : ℝ≥0∞ :=
  cylMinimalYOn A k α 1 (cylinder n R) (fun p => (cylinderValue q p).1.val)
    (fun p => (cylinderValue q p).2.1) (fun p => (cylinderValue q p).2.2)

theorem SimonMixedSourceSpace.mixedY_le (q : SimonMixedSourceSpace A k n s α R) :
    mixedY q ≤ ENNReal.ofReal (6 * ‖q‖) := by
  refine cylMinimalYOn_le_of_jointCylinderSource q (fun p => (cylinderValue q p).1.val)
    (fun p => (cylinderValue q p).2.1) (fun p => (cylinderValue q p).2.2) ?_
  intro p
  have he : cylinderValue q p.point = q p := by
    simpa only [cylinderValue, dite_eq_left p.property] using
      (show q (JointCylinder.ofMem p.point p.property) = q p from rfl)
  rw [he]

end
end Schauder.Analyticity
