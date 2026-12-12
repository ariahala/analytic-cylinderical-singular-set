import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonShapeCurrent
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationCurrent

/-! # Translational form of the base coefficient of a transverse variation -/

namespace Schauder.Analyticity

open Metric Set

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

set_option synthInstance.maxHeartbeats 100000 in
/-- For the coefficient of a base test derivative, only the value of the
moving field enters. A scaled transverse value gives that scalar times the
corresponding translation flux. -/
theorem shapeCoefficient_succ_eq_smul_translationCellFlux_of_value
    (hk : k = l+1) (W : Point n → Γ → Vec (d+n)) (i : Fin A.count) (j : Fin (n+1))
    (p : Point n) (x : Vec l) (r : ℝ) (w : Vec d)
    (hW : W p (A.param i x) = r • (splitCoords d n).symm (w,0)) :
    P.shapeCoefficient hk W i j.succ (p,x) = r * P.translationCellFlux hk w i j (p,x) := by
  let T := simonEuclideanChartCoords n hk
  let z := T.symm (p,x)
  have hWz : simonEuclideanVelocity A hk i W z = r • (splitCoords d n).symm (w,0) := by
    change W (T (T.symm (p,x))).1 (A.param i (T (T.symm (p,x))).2) = _
    rw [T.apply_symm_apply]
    exact hW
  have hframe :
      simonShapeFrameVariation hk (simonEuclideanVelocity A hk i W) j.succ z =
        r • simonTranslationFrameVariation hk w j := by
    ext y : 1
    simp only [simonShapeFrameVariation, Fin.cases_succ, hWz, simonTranslationFrameVariation,
      smul_apply, ContinuousLinearMap.smulRight_apply]
    exact smul_comm _ _ _
  unfold shapeCoefficient translationCellFlux
  dsimp only
  rw [show simonShapeFrameVariation hk (simonEuclideanVelocity A hk i W) j.succ
    ((simonEuclideanChartCoords n hk).symm (p,x)) = _ from hframe, map_smul, smul_eq_mul]

end SimonPhysicalSlice

end

end Schauder.Analyticity
