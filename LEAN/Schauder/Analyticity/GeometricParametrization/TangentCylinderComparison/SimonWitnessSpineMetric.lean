import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonData
import Schauder.PDE.Radial.Coordinates.FlatCartesianChart

/-! # Euclidean distances in the transverse and spine coordinates -/

namespace Schauder.Analyticity

variable {d n : ℕ}

/-- The two coordinate blocks contribute additively to the squared ambient norm. -/
theorem norm_sq_splitCoords_symm (p : Vec d × Vec n) :
    ‖(splitCoords d n).symm p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (finAddEquivProd_volume_and_norm d n).2 ((splitCoords d n).symm p)

/-- The squared ambient distance is the sum of the squared distances in the two blocks. -/
theorem dist_sq_splitCoords (X Y : Vec (d + n)) :
    dist X Y ^ 2 = ‖(splitCoords d n X).1 - (splitCoords d n Y).1‖ ^ 2 +
      ‖(splitCoords d n X).2 - (splitCoords d n Y).2‖ ^ 2 := by
  rw [dist_eq_norm]
  simpa only [map_sub, Prod.fst_sub, Prod.snd_sub] using
    (finAddEquivProd_volume_and_norm d n).2 (X - Y)

end Schauder.Analyticity
