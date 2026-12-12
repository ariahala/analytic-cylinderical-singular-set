import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.CylHolderNonlinearDifference
import Schauder.Analyticity.Foundations.SharedAnalysis.NonlinearFourPointBound

/-! # A nonlinear difference estimate in the cylinder Hölder norm -/

namespace Schauder.Analyticity

open Set
open scoped ENNReal NNReal

variable {n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A uniformly small differential and a Lipschitz bound for that differential
give a small nonlinear difference estimate on fields with small Hölder norm. -/
theorem cylHolder_comp_sub_comp_le_of_lipschitz_fderiv
    {K : Set E} (hK : Convex ℝ K) {Q : E → F} {DQ : E → E →L[ℝ] F}
    {u v : Point n → E} {α : ℝ≥0} {R B M C D : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (huK : ∀ p ∈ cylinder n R, u p ∈ K) (hvK : ∀ p ∈ cylinder n R, v p ∈ K)
    (hDerivative : ∀ a ∈ K, HasFDerivAt Q (DQ a) a)
    (hSmall : ∀ a ∈ K, ‖DQ a‖ ≤ B)
    (hLipschitz : ∀ a ∈ K, ∀ b ∈ K, ‖DQ a - DQ b‖ ≤ M * ‖a - b‖)
    (hu : cylHolder α R u ≤ ENNReal.ofReal C) (hv : cylHolder α R v ≤ ENNReal.ofReal C)
    (hdiff : cylHolder α R (fun p => u p - v p) ≤ ENNReal.ofReal D) :
    cylHolder α R (fun p => Q (u p) - Q (v p)) ≤ ENNReal.ofReal ((2 * B + M * C) * D) := by
  have hTwo (a : E) (ha : a ∈ K) (b : E) (hb : b ∈ K) : ‖Q a - Q b‖ ≤ B * ‖a - b‖ :=
    hK.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hDerivative z hz).hasFDerivWithinAt) hSmall hb ha
  have h := cylHolder_comp_sub_comp_le_of_fourPoint Q hB hM hC hD huK hvK hTwo
    (fun _ ha _ hb _ hc _ hd =>
      norm_sub_increment_le_of_lipschitz_fderiv hK hM hDerivative hSmall hLipschitz ha hb hc hd)
    hu hv hdiff
  rw [show (2 * B + M * C) * D = 2 * B * D + M * C * D by ring]
  exact h

end Schauder.Analyticity
