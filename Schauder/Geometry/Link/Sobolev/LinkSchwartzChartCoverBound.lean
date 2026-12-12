import Schauder.Geometry.Link.Sobolev.LinkChartCutoffSobolevLower
import Schauder.Geometry.Link.Sobolev.LinkSmoothSobolevRealization

/-! # Reassemble the global weighted Sobolev bound from local chart bounds -/

namespace Schauder

open Filter MeasureTheory Metric Set
open scoped ENNReal SchwartzMap Topology

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Schwartz functions that agree with a smooth section near each point
of a finite chart cover control its global angular Sobolev norm. The
same cover and constant work for every section and its representatives. -/
theorem LinkAtlas.exists_norm_sq_smoothLinkSobolev_le_of_schwartz_chart_cover
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ) {k : ℕ}
    (i : Fin k → Fin A.count) (x : Fin k → Vec l) (r : Fin k → ℝ)
    (hsource : ∀ b, closedBall (x b) (r b) ⊆ (A.param (i b)).source)
    (hcover : ∀ θ : Γ, ∃ b, θ ∈ A.param (i b) '' ball (x b) (r b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothNormalSection A) (z : Fin k → 𝓢(Vec l, ComplexVec d)),
      (∀ b p, p ∈ ball (x b) (r b) → (⇑(z b) : Vec l → ComplexVec d) =ᶠ[𝓝 p]
        fun q => euclideanOfReal (u.val (A.param (i b) q)).val) →
      ‖smoothLinkSobolev A hsphere s u‖ ^ 2 ≤
        C * ∑ b, ‖SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 (z b)‖ ^ 2 := by
  classical
  choose c hc hPatch using fun b : Fin k =>
    A.exists_weighted_frame_energy_le_schwartz_chart_norm hsphere (i b) s
      (isCompact_closedBall (x b) (r b)) (hsource b)
  let C := ∑ b : Fin k, c b
  have hC : 0 ≤ C := Finset.sum_nonneg fun b _ => hc b
  refine ⟨C,hC,?_⟩
  intro u z hz
  let v := smoothLinkSobolev A hsphere s u
  let w (b : Fin k) := ‖SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 (z b)‖ ^ 2
  have hv := A.ofReal_norm_sq_smoothLinkJet_le_sum_chart_ball_energies hsphere u v.val
    (ae_smoothLinkSobolev A hsphere u) i x r
    (fun b => ball_subset_closedBall.trans (hsource b)) hcover
  have hWeight : 0 ≤ C * ∑ b, w b := mul_nonneg hC (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply (ENNReal.ofReal_le_ofReal_iff hWeight).mp
  calc
    ENNReal.ofReal (‖v‖ ^ 2) ≤ _ := hv
    _ ≤ ∑ b : Fin k, ENNReal.ofReal (c b * w b) :=
      Finset.sum_le_sum fun b _ => hPatch b u (z b) measurableSet_ball ball_subset_closedBall (hz b)
    _ = ENNReal.ofReal (∑ b : Fin k, c b * w b) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun b _ => mul_nonneg (hc b) (sq_nonneg _)]
    _ ≤ ENNReal.ofReal (C * ∑ b, w b) := by
      apply ENNReal.ofReal_le_ofReal
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun b hb =>
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hc j) hb) (sq_nonneg _)

end Schauder
