import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAnnulusCollarGraph
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAlignedAnnulusMass

/-! # Euclidean balls inside the enlarged aligned annulus -/

namespace Schauder.Analyticity

open Metric Set

variable {d n : ℕ}

/-- Every point of the solid admits a ball of a fixed fraction of the
annulus scale inside the larger regular collar. -/
theorem ball_subset_alignedAnnularCollar_of_solid
    (L : Vec n →L[ℝ] Vec d) (p : Vec (d+n)) {x : Vec (d+n)} {ρ t : ℝ}
    (hρ : 0 < ρ) (ht : t ≤ ρ/32)
    (hx : simonAmbientToAligned L (x-p) ∈ annularSolid ρ) :
    ball x t ⊆ (fun z => simonAmbientToAligned L (z-p)) ⁻¹' annularCollar ρ := by
  intro z hz
  let F (z : Vec (d+n)) := simonAmbientToAligned L (z-p)
  have hInv (w : Vec (d+n)) : simonAlignedToAmbient L (F w) = w-p := by
    simp only [F, simonAlignedToAmbient, simonAmbientToAligned, spineRotation_inverseSpineRotation,
      ContinuousLinearEquiv.symm_apply_apply]
  have hSq := dist_sq_simonAlignedToAmbient L (F z) (F x)
  rw [hInv, hInv, dist_sub_right] at hSq
  have hFst : ‖(F z).1 - (F x).1‖ ≤ dist z x := by
    apply (sq_le_sq₀ (norm_nonneg _) dist_nonneg).mp
    nlinarith only [hSq, sq_nonneg ‖(F z).2 - (F x).2‖]
  have hSnd : ‖(F z).2 - (F x).2‖ ≤ dist z x := by
    apply (sq_le_sq₀ (norm_nonneg _) dist_nonneg).mp
    nlinarith only [hSq, sq_nonneg ‖(F z).1 - (F x).1‖]
  obtain ⟨hl, hh⟩ := abs_le.mp ((abs_norm_sub_norm_le (F z).1 (F x).1).trans hFst)
  have hAxial := (norm_sub_norm_le (F z).2 (F x).2).trans hSnd
  have hzx : dist z x < ρ/32 := (mem_ball.mp hz).trans_le ht
  change ρ/2 < ‖(F x).1‖ ∧ ‖(F x).1‖ < 2*ρ ∧ ‖(F x).2‖ < 2*ρ at hx
  change (7/16)*ρ < ‖(F z).1‖ ∧ ‖(F z).1‖ < (9/4)*ρ ∧ ‖(F z).2‖ < (9/4)*ρ
  exact ⟨by linarith only [hl,hzx,hx.1,hρ], by linarith only [hh,hzx,hx.2.1,hρ],
    by linarith only [hAxial,hzx,hx.2.2,hρ]⟩

end Schauder.Analyticity
