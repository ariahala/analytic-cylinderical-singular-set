import Schauder.Estimates.DegreeOne.Reduction.DegreeOneWeightedProducts
import Schauder.PDE.Radial.Coordinates.FlatRadialRayGradient

namespace Schauder

open Filter Set
open scoped BigOperators ContDiff Topology

/-- The gradient trace of a degree-one height is the radial derivative of its
ambient extension, inserted into the degree-one correction. -/
theorem degree_one_ray_gradient_trace {k n d : ℕ} (i : Fin k)
    (z : Point n → Vec d) (W : Vec (k + n) → Vec d)
    (hW : ContDiffOn ℝ 1 W (Metric.ball 0 (3 / 4)))
    (hZero : ∀ y ∈ Metric.ball 0 (1 / 2), W (flatRadialRay i (0,y)) = 0)
    (hEq : EqOn (fun p : Point n => p.1 • z p) (W ∘ flatRadialRay i)
      (cylinder n (1 / 2))) :
    ∀ y ∈ Metric.ball 0 (1 / 2), has_spine_value (1 / 2)
      (cylGradient (fun p : Point n => p.1 • z p)) y
      (degreeOneGradientCorrection n d
        (fderiv ℝ W (flatRadialRay i (0,y))
          (flatRadialRay i (radialDir n)))) := by
  intro y hy
  let J : Point n →L[ℝ] Vec (k + n) := flatRadialRay i
  let D : Set (Point n) := cylinder n (1 / 2)
  let q : Point n := (0,y)
  let B : Set (Vec (k+n)) := Metric.ball 0 (3/4)
  have hqB : J q ∈ B := by
    rw [Metric.mem_ball, dist_zero_right]
    have hy' : ‖y‖ < (1 / 2 : ℝ) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hy
    change ‖flatRadialRay i (0,y)‖ < (3 / 4 : ℝ)
    by_contra! hlarge
    have hsqLarge : (3 / 4 : ℝ) ^ 2 ≤ ‖flatRadialRay i (0,y)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖flatRadialRay i (0,y)‖ - 3 / 4)]
    have hysq : ‖y‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      have hprod := mul_pos (by positivity : (0 : ℝ) < 1 / 2 + ‖y‖) (sub_pos.mpr hy')
      nlinarith
    have hsq := norm_sq_flatRadialRay i (0,y)
    nlinarith [hsq]
  have hD : IsOpen D := isOpen_Ioo.prod Metric.isOpen_ball
  have hJ (p : Point n) (hp : p ∈ D) : J p ∈ B :=
    flatRadialRay_halfCylinder_ball_subset i hp
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 64))
  have hcoord (j : Fin (n+1)) (p : Point n) (hp : p ∈ D) :
      (cylGradient (fun x : Point n => x.1 • z x) p) j =
        fderiv ℝ W (J p) (J (coordDir n j)) := by
    have hWd : DifferentiableAt ℝ W (J p) :=
      (hW.contDiffAt (Metric.isOpen_ball.mem_nhds (hJ p hp))).differentiableAt (by decide)
    have hc : fderiv ℝ (W ∘ J) p = (fderiv ℝ W (J p)).comp J :=
      (hWd.hasFDerivAt.comp p J.hasFDerivAt).fderiv
    have he : (fun x : Point n => x.1 • z x) =ᶠ[𝓝 p] W ∘ J := by
      filter_upwards [hD.mem_nhds hp] with x hx
      exact hEq hx
    change fderiv ℝ (fun x : Point n => x.1 • z x) p (coordDir n j) = _
    rw [he.fderiv_eq, hc, ContinuousLinearMap.comp_apply]
  have hcont (j : Fin (n+1)) :
      ContinuousAt (fun p : Point n => fderiv ℝ W (J p) (J (coordDir n j))) q := by
    have hW' : ContinuousOn (fderiv ℝ W) B :=
      hW.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
    exact ((hW'.continuousAt (Metric.isOpen_ball.mem_nhds hqB)).comp
      J.continuous.continuousAt).clm_apply continuousAt_const
  have htrace : Tendsto
      (cylGradient (fun p : Point n => p.1 • z p))
      (nhdsWithin q D)
      (𝓝 (degreeOneGradientCorrection n d
        (fderiv ℝ W (J q) (J (radialDir n))))) := by
    have hcoords : Tendsto
        (fun p : Point n => (cylGradient (fun x : Point n => x.1 • z x) p).ofLp)
        (nhdsWithin q D)
        (𝓝 (degreeOneGradientCorrection n d
          (fderiv ℝ W (J q) (J (radialDir n)))).ofLp) := by
      apply tendsto_pi_nhds.mpr
      intro j
      have hderiv : Tendsto (fun p : Point n => fderiv ℝ W (J p) (J (coordDir n j)))
          (nhdsWithin q D) (𝓝 (fderiv ℝ W (J q) (J (coordDir n j)))) :=
        (hcont j).continuousWithinAt.tendsto
      have hval :
          fderiv ℝ W (J q) (J (coordDir n j)) =
            degreeOneGradientCorrection n d
              (fderiv ℝ W (J q) (J (radialDir n))) j := by
        rw [degree_one_gradient_correction_apply]
        cases j using Fin.cases with
        | zero => simp [coordDir, radialDir]
        | succ l =>
            have hzero : DifferentiableAt ℝ W (J q) :=
              (hW.contDiffAt (Metric.isOpen_ball.mem_nhds hqB)).differentiableAt (by decide)
            let S : Vec n →L[ℝ] Point n := ContinuousLinearMap.inr ℝ ℝ (Vec n)
            have hfunc : (fun t : Vec n => W (J (0,t))) =ᶠ[𝓝 y] fun _ => (0 : Vec d) := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hy] with t ht
              exact hZero t ht
            have hvan : fderiv ℝ (fun t : Vec n => W (J (0,t))) y = 0 :=
              hfunc.fderiv_eq.trans (congrFun (fderiv_const (0 : Vec d)) y)
            have hslice : HasFDerivAt (fun t : Vec n => ((0,t) : Point n)) S y :=
              hasFDerivAt_prodMk_right (𝕜 := ℝ) 0 y
            have hc : fderiv ℝ (fun t : Vec n => W (J (0,t))) y =
                ((fderiv ℝ W (J q)).comp J).comp S :=
              ((hzero.hasFDerivAt.comp (0,y) J.hasFDerivAt).comp y hslice).fderiv
            rw [hc] at hvan
            have htangent := congrArg
              (fun L : Vec n →L[ℝ] Vec d => L (EuclideanSpace.single l 1)) hvan
            simpa [ContinuousLinearMap.comp_apply, S, coordDir, tangentDir] using htangent
      have heq :
          (fun p : Point n => (cylGradient (fun x : Point n => x.1 • z x) p).ofLp j) =ᶠ[nhdsWithin q D]
            (fun p : Point n => fderiv ℝ W (J p) (J (coordDir n j))) := by
        filter_upwards [self_mem_nhdsWithin] with p hp
        exact hcoord j p hp
      have hderiv' := (tendsto_congr' heq).mpr hderiv
      simpa [hval] using hderiv'
    have hconv := (PiLp.continuous_toLp (p := 2)
      (β := fun _ : Fin (n+1) => Vec d)).tendsto
        (degreeOneGradientCorrection n d
          (fderiv ℝ W (J q) (J (radialDir n)))).ofLp
    exact hconv.comp hcoords
  change Tendsto _ (nhdsWithin q D) _
  simpa [q, D, J] using htrace

end Schauder
