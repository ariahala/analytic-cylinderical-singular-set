import Schauder.PDE.Radial.Coordinates.FlatRadialRay
import Schauder.Analysis.Holder.CoordinateArrayBounds

namespace Schauder

open Set Filter
open scoped BigOperators NNReal ENNReal Topology

/-- The gradient estimate on a flat ball restricts to the cylinder gradient
along a radial coordinate ray. -/
theorem cylHolder_cylGradient_le_of_flatRadialRay {k n d : ℕ}
    (i : Fin k) (α A : ℝ≥0) (v : Point n → Vec d) (V : Vec (k + n) → Vec d)
    (hV : ContDiffOn ℝ 1 V (Metric.ball 0 (3 / 4)))
    (hsize : ∀ x ∈ Metric.ball 0 (3 / 4), ‖fderiv ℝ V x‖ ≤ (A : ℝ))
    (hinc : HolderOnWith A α (fderiv ℝ V) (Metric.ball 0 (3 / 4)))
    (heq : EqOn v (V ∘ flatRadialRay i) (cylinder n (1 / 2))) :
    cylHolder α (1 / 2) (cylGradient v) ≤
      (((∑ _ : Fin (n + 1), A) + (∑ _ : Fin (n + 1), A) : ℝ≥0) : ℝ≥0∞) := by
  let J : Point n →L[ℝ] Vec (k + n) := flatRadialRay i
  let D := cylinder n (1 / 2)
  let B : Set (Vec (k + n)) := Metric.ball 0 (3 / 4)
  have hD : IsOpen D := isOpen_Ioo.prod Metric.isOpen_ball
  have hJ (p : Point n) (hp : p ∈ D) : J p ∈ B :=
    flatRadialRay_halfCylinder_ball_subset i hp
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 64))
  have hDcoord (j : Fin (n + 1)) (p : Point n) (hp : p ∈ D) :
      dirDeriv (coordDir n j) v p = fderiv ℝ V (J p) (J (coordDir n j)) := by
    have hVd : DifferentiableAt ℝ V (J p) :=
      (hV.contDiffAt (Metric.isOpen_ball.mem_nhds (hJ p hp))).differentiableAt (by decide)
    have hchain : fderiv ℝ (V ∘ J) p = (fderiv ℝ V (J p)).comp J :=
      (hVd.hasFDerivAt.comp p J.hasFDerivAt).fderiv
    have he : v =ᶠ[𝓝 p] V ∘ J := by
      filter_upwards [hD.mem_nhds hp] with q hq using heq hq
    change fderiv ℝ v p (coordDir n j) = _
    simp only [he.fderiv_eq, hchain, ContinuousLinearMap.comp_apply]
  apply cylHolder_piLp_two_le_of_pointwise α (1 / 2)
    (fun j => dirDeriv (coordDir n j) v) (fun _ => A) (fun _ => A)
  · intro j p hp
    rw [hDcoord j p hp]
    have hnorm := (fderiv ℝ V (J p)).le_opNorm (J (coordDir n j))
    change ‖fderiv ℝ V (J p) (J (coordDir n j))‖ ≤ _
    exact hnorm.trans (by
      simpa only [J, norm_flatRadialRay_coordDir, mul_one] using hsize (J p) (hJ p hp))
  · intro j p hp q hq
    rw [hDcoord j p hp, hDcoord j q hq]
    let w := J (coordDir n j)
    let L := fderiv ℝ V (J p) - fderiv ℝ V (J q)
    change ‖L w‖ ≤ (A : ℝ) * jointDist p q ^ (α : ℝ)
    have hn : ‖w‖ = 1 := norm_flatRadialRay_coordDir i j
    have hb : ‖L‖ ≤ (A : ℝ) * dist (J p) (J q) ^ (α : ℝ) := by
      simpa only [L, dist_eq_norm] using hinc.dist_le (hJ p hp) (hJ q hq)
    have he := (L.le_opNorm w).trans (by simpa only [hn, mul_one] using hb)
    exact he.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (dist_flatRadialRay_le_jointDist i p q) α.coe_nonneg)
      A.coe_nonneg)

end Schauder
