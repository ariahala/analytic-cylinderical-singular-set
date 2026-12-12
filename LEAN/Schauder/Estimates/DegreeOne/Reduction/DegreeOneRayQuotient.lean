import Schauder.PDE.Radial.Coordinates.FlatRadialRayCoordinates
import Schauder.Analysis.Holder.CylinderHolderBound

namespace Schauder

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval NNReal Topology

private theorem degree_one_ray_segment_mem_ball {k n : ℕ} (i : Fin k)
    {p : Point n} (hr : p.1 ∈ Icc (0 : ℝ) (1 / 2))
    (hy : p.2 ∈ Metric.ball (0 : Vec n) (1 / 2)) :
    flatRadialRay i p ∈ Metric.ball 0 (3 / 4) := by
  have hy' : ‖p.2‖ < (1 / 2 : ℝ) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hy
  rw [Metric.mem_ball, dist_zero_right]
  by_contra! h
  nlinarith only [norm_sq_flatRadialRay i p,
    mul_nonneg (sub_nonneg.mpr hr.2) (add_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hr.1),
    mul_nonneg (sub_nonneg.mpr hy'.le) (show 0 ≤ (1 / 2 : ℝ) + ‖p.2‖ by positivity),
    mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ ‖flatRadialRay i p‖ + (3 / 4 : ℝ) by positivity)]

/-- The quotient of a vanishing ray height by the radius is the average
of its radial derivative. Its Hölder constant is controlled on the full
half-cylinder, including limits to the spine. -/
theorem degree_one_ray_quotient_bounds {k n d : ℕ} (i : Fin k)
    (α A : ℝ≥0) (hα : 0 < α) (z : Point n → Vec d) (W : Vec (k + n) → Vec d)
    (hW : ContDiffOn ℝ 1 W (Metric.ball 0 (3 / 4)))
    (hD : ∀ x ∈ Metric.ball 0 (3 / 4), ‖fderiv ℝ W x‖ ≤ (A : ℝ))
    (hH : HolderOnWith A α (fderiv ℝ W) (Metric.ball 0 (3 / 4)))
    (hZero : ∀ y ∈ Metric.ball 0 (1 / 2), W (flatRadialRay i (0, y)) = 0)
    (hEq : EqOn (fun p : Point n => p.1 • z p) (W ∘ flatRadialRay i)
      (cylinder n (1 / 2))) :
    cylHolder α (1 / 2) z ≤ ((A + A : ℝ≥0) : ℝ≥0∞) ∧
    ∀ y ∈ Metric.ball 0 (1 / 2), has_spine_value (1 / 2) z y
      (fderiv ℝ W (flatRadialRay i (0, y)) (flatRadialRay i (radialDir n))) := by
  let J : Point n →L[ℝ] Vec (k + n) := flatRadialRay i
  let D := cylinder n (1 / 2)
  let O : Set (Vec (k + n)) := Metric.ball 0 (3 / 4)
  let a (p : Point n) := fderiv ℝ W (J p) (J (radialDir n))
  let Y (p : Point n) (s : ℝ) : Point n := (s * p.1, p.2)
  let U := Icc (0 : ℝ) (1 / 2) ×ˢ Metric.ball (0 : Vec n) (1 / 2)
  have hJO : MapsTo J U O := fun _ hp => degree_one_ray_segment_mem_ball i hp.1 hp.2
  have hY (p : Point n) (hp : p ∈ U) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      Y p s ∈ U := by
    refine ⟨⟨mul_nonneg hs.1 hp.1.1, ?_⟩, hp.2⟩
    exact (mul_le_of_le_one_left hp.1.1 hs.2).trans hp.1.2
  have hDU : D ⊆ U := fun _ hp => ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2⟩
  have hE : ‖J (radialDir n)‖ = 1 := norm_flatRadialRay_coordDir i 0
  have hSize (p : Point n) (hp : p ∈ U) : ‖a p‖ ≤ (A : ℝ) := by
    have h := (fderiv ℝ W (J p)).le_opNorm (J (radialDir n))
    rw [hE, mul_one] at h
    exact h.trans (hD _ (hJO hp))
  have hInc (p q : Point n) (hp : p ∈ U) (hq : q ∈ U) :
      ‖a p - a q‖ ≤ (A : ℝ) * jointDist p q ^ (α : ℝ) := by
    let L := fderiv ℝ W (J p) - fderiv ℝ W (J q)
    have h := L.le_opNorm (J (radialDir n))
    rw [hE, mul_one] at h
    have hL : ‖L‖ ≤ (A : ℝ) * dist (J p) (J q) ^ (α : ℝ) := by
      simpa only [L, dist_eq_norm] using hH.dist_le (hJO hp) (hJO hq)
    exact (h.trans hL).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (dist_flatRadialRay_le_jointDist i p q) α.coe_nonneg)
      A.coe_nonneg)
  have hDist (p q : Point n) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      jointDist (Y p s) (Y q s) ≤ jointDist p q := by
    change |s * p.1 - s * q.1| + ‖p.2 - q.2‖ ≤ |p.1 - q.1| + ‖p.2 - q.2‖
    rw [← mul_sub, abs_mul, abs_of_nonneg hs.1]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hs.2) le_rfl
  have hInt (p : Point n) (hp : p ∈ U) :
      IntervalIntegrable (fun s => a (Y p s)) volume 0 1 := by
    have hc : Continuous (Y p) := (continuous_id.mul continuous_const).prodMk continuous_const
    have hAc : ContinuousOn a U :=
      (((hH.continuousOn hα).comp J.continuous.continuousOn hJO).clm_apply continuousOn_const)
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hAc.comp hc.continuousOn (fun s hs => hY p hp s hs)
  have hQuot (p : Point n) (hp : p ∈ D) : z p = ∫ s in (0 : ℝ)..1, a (Y p s) := by
    have hDeriv (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun s => W (J (Y p s))) (p.1 • a (Y p s)) s := by
      rw [uIcc_of_le zero_le_one] at hs
      have hAt : DifferentiableAt ℝ W (J (Y p s)) :=
        (hW.contDiffAt (Metric.isOpen_ball.mem_nhds (hJO (hY p (hDU hp) s hs)))).differentiableAt
          (by decide)
      have hPath : HasDerivAt (Y p) (p.1 • radialDir n) s := by
        have h1 : HasDerivAt (fun t : ℝ => t * p.1) p.1 s := by
          simpa only [one_mul, id_eq] using (hasDerivAt_id s).mul_const p.1
        simpa [Y, radialDir] using h1.prodMk (hasDerivAt_const s p.2)
      have hh := (hAt.hasFDerivAt.comp (Y p s) J.hasFDerivAt).comp_hasDerivAt s hPath
      simpa only [a, ContinuousLinearMap.comp_apply, map_smul, Function.comp_def] using hh
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv ((hInt p (hDU hp)).smul p.1)
    rw [intervalIntegral.integral_smul] at h
    have hY0 : Y p 0 = (0, p.2) := by simp [Y]
    have hY1 : Y p 1 = p := by simp [Y]
    have hEqp : W (J p) = p.1 • z p := (hEq hp).symm
    rw [hY0, hY1, hZero p.2 hp.2, sub_zero, hEqp] at h
    exact (smul_right_injective (Vec d) hp.1.1.ne' h).symm
  have hIntInc (p q : Point n) (hp : p ∈ U) (hq : q ∈ U) :
      ‖(∫ s in (0 : ℝ)..1, a (Y p s)) - (∫ s in (0 : ℝ)..1, a (Y q s))‖ ≤
        (A : ℝ) * jointDist p q ^ (α : ℝ) := by
    rw [← intervalIntegral.integral_sub (hInt p hp) (hInt q hq)]
    have he := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s => a (Y p s) - a (Y q s)) (a := 0) (b := 1)
      (C := (A : ℝ) * jointDist p q ^ (α : ℝ)) (by
        intro s hs
        rw [uIoc_of_le zero_le_one] at hs
        have hS : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
        exact (hInc _ _ (hY p hp s hS) (hY q hq s hS)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
            (add_nonneg (abs_nonneg _) (norm_nonneg _)) (hDist p q s hS) α.coe_nonneg)
            A.coe_nonneg))
    simpa using he
  refine ⟨cylHolder_le_of_pointwise α (1 / 2) z A A ?_ ?_, ?_⟩
  · intro p hp
    rw [hQuot p hp]
    have he := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s => a (Y p s)) (a := 0) (b := 1) (C := (A : ℝ)) (by
        intro s hs
        rw [uIoc_of_le zero_le_one] at hs
        exact hSize _ (hY p (hDU hp) s ⟨hs.1.le, hs.2⟩))
    simpa using he
  · intro p hp q hq
    rw [hQuot p hp, hQuot q hq]
    exact hIntInc p q (hDU hp) (hDU hq)
  · intro y hy
    change Tendsto z (𝓝[D] (0, y)) (𝓝 (a (0, y)))
    let q : Point n := (0, y)
    have hq : q ∈ U := ⟨⟨le_rfl, by norm_num⟩, hy⟩
    have he : (∫ s in (0 : ℝ)..1, a (Y q s)) = a q := by
      have heq (s : ℝ) : Y q s = q := by simp [q, Y]
      simp only [heq, intervalIntegral.integral_const, sub_zero, one_smul]
    have hLim : Tendsto (fun p : Point n => (A : ℝ) * jointDist p q ^ (α : ℝ))
        (𝓝[D] q) (𝓝 0) := by
      have hC : Continuous (fun p : Point n => jointDist p q) :=
        (continuous_fst.sub continuous_const).abs.add (continuous_snd.sub continuous_const).norm
      have h : Continuous (fun p : Point n => (A : ℝ) * jointDist p q ^ (α : ℝ)) :=
        continuous_const.mul (hC.rpow_const (fun _ => Or.inr α.coe_nonneg))
      simpa only [jointDist, sub_self, abs_zero, norm_zero, add_zero,
        Real.zero_rpow (NNReal.coe_pos.mpr hα).ne', mul_zero] using
          (h.continuousWithinAt (s := D) (x := q)).tendsto
    have hDiff : Tendsto (fun p : Point n => z p - a q) (𝓝[D] q) (𝓝 0) := by
      apply squeeze_zero_norm' _ hLim
      filter_upwards [self_mem_nhdsWithin (s := D) (a := q)] with p hp
      rw [hQuot p hp, ← he]
      exact hIntInc p q (hDU hp) hq
    simpa only [sub_add_cancel, zero_add] using
      hDiff.add (tendsto_const_nhds (x := a q))

end Schauder
