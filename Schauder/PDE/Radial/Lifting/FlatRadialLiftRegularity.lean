import Schauder.PDE.Radial.Coordinates.FlatCartesianChart

namespace Schauder

/-- The flat radial lift on the punctured unit ball takes its arguments in the
positive cylinder and retains the original function's (C^2) regularity. -/
theorem flatRadialLift_contDiffOn_and_mem_cylinder {k n d : ℕ}
    (z : Point n → Vec d) (hz : ContDiffOn ℝ 2 z (cylinder n 1)) :
    let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    let Ω : Set (Vec (k + n)) := Metric.ball 0 1 \ {x | (L x).1 = 0}
    let T (x : Vec (k + n)) : Point n := (‖(L x).1‖, (L x).2)
    (∀ x ∈ Ω, T x ∈ cylinder n 1) ∧ ContDiffOn ℝ 2 (z ∘ T) Ω := by
  intro L Ω T
  have hopen : IsOpen (cylinder n 1) := isOpen_Ioo.prod Metric.isOpen_ball
  have hmem (x : Vec (k + n)) (hx : x ∈ Ω) : T x ∈ cylinder n 1 := by
    have hxB : ‖x‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx.1
    have hx0 : (L x).1 ≠ 0 := hx.2
    have hsplit : ‖x‖ ^ 2 = ‖(L x).1‖ ^ 2 + ‖(L x).2‖ ^ 2 :=
      (finAddEquivProd_volume_and_norm k n).2 x
    have hsquare : ‖x‖ ^ 2 < 1 := by
      nlinarith only [mul_pos (sub_pos.mpr hxB)
        (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x))]
    have hrad : ‖(L x).1‖ < 1 := by
      by_contra! h
      have hsq : 0 ≤ (‖(L x).1‖ - 1) * (‖(L x).1‖ + 1) :=
        mul_nonneg (sub_nonneg.mpr h) (add_nonneg (norm_nonneg _) zero_le_one)
      nlinarith only [hsplit, hsquare, sq_nonneg ‖(L x).2‖, hsq]
    have htan : ‖(L x).2‖ < 1 := by
      by_contra! h
      have hsq : 0 ≤ (‖(L x).2‖ - 1) * (‖(L x).2‖ + 1) :=
        mul_nonneg (sub_nonneg.mpr h) (add_nonneg (norm_nonneg _) zero_le_one)
      nlinarith only [hsplit, hsquare, sq_nonneg ‖(L x).1‖, hsq]
    exact ⟨⟨norm_pos_iff.mpr hx0, hrad⟩,
      Metric.mem_ball.mpr (by rwa [dist_zero_right])⟩
  refine ⟨hmem, fun x hx => ?_⟩
  let P : Vec (k + n) →L[ℝ] Vec k :=
    (ContinuousLinearMap.fst ℝ (Vec k) (Vec n)).comp L.toContinuousLinearMap
  let Q : Vec (k + n) →L[ℝ] Vec n :=
    (ContinuousLinearMap.snd ℝ (Vec k) (Vec n)).comp L.toContinuousLinearMap
  have hx0 : P x ≠ 0 := hx.2
  have hP : ContDiffAt ℝ 2 (fun y => ‖P y‖) x :=
    (contDiffAt_norm ℝ hx0).comp x P.contDiff.contDiffAt
  have hQ : ContDiffAt ℝ 2 Q x := Q.contDiff.contDiffAt
  have hT : ContDiffAt ℝ 2 T x := hP.prodMk hQ
  exact ((hz.contDiffAt (hopen.mem_nhds (hmem x hx))).comp x hT).contDiffWithinAt

end Schauder
