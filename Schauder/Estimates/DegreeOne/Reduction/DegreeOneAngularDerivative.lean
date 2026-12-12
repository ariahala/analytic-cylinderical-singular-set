import Schauder.PDE.Radial.Coordinates.FlatCartesianChart
import Schauder.PDE.Radial.Coordinates.RadialLineNormDerivatives

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Interval NNReal Topology RealInnerProductSpace

theorem degree_one_normalized_coordinate_radial_deriv :
∀ {k n : ℕ} (i : Fin k) (p : Vec k × Vec n), p.1 ≠ 0 →
    let θ (x : Vec k × Vec n) : ℝ := x.1 i / ‖x.1‖
    ContDiffAt ℝ ∞ θ p ∧
      (∑ j : Fin k, (p.1 j / ‖p.1‖) *
        fderiv ℝ θ p (EuclideanSpace.single j 1, 0)) = 0 := by
  intro k n i p hp
  letI : ContinuousSMul ℝ (Vec k × Vec n) := Prod.continuousSMul
  let θ : Vec k × Vec n → ℝ := fun x => x.1 i / ‖x.1‖
  change ContDiffAt ℝ ∞ θ p ∧
    (∑ j : Fin k, (p.1 j / ‖p.1‖) *
      fderiv ℝ θ p (EuclideanSpace.single j 1, 0)) = 0
  let fst := ContinuousLinearMap.fst ℝ (Vec k) (Vec n)
  let coord (j : Fin k) : Vec k →L[ℝ] ℝ := EuclideanSpace.proj j
  have hnum : ContDiffAt ℝ ∞ (fun x : Vec k × Vec n => x.1 i) p :=
    ((coord i).comp fst).contDiff.contDiffAt
  have hfst : ContDiffAt ℝ ∞ fst p := fst.contDiff.contDiffAt
  have hden : ContDiffAt ℝ ∞ (fun x : Vec k × Vec n => ‖x.1‖) p :=
    (contDiffAt_norm ℝ hp).comp p hfst
  have hnorm : 0 < ‖p.1‖ := norm_pos_iff.mpr hp
  have hθ : ContDiffAt ℝ ∞ θ p := hnum.div hden hnorm.ne'
  refine ⟨hθ, ?_⟩

  let v : Vec k × Vec n := (p.1, 0)
  let line : ℝ → Vec k × Vec n := fun t => p + t • v
  have hline0 : line 0 = p := by
    simp only [line, zero_smul, add_zero]
  have hline : HasDerivAt line v 0 := by
    simpa only [line, id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
  have hF : HasFDerivAt θ (fderiv ℝ θ p) (line 0) := by
    rw [hline0]
    exact (hθ.differentiableAt (by simp)).hasFDerivAt
  have hcomp : HasDerivAt (θ ∘ line) (fderiv ℝ θ p v) 0 :=
    hF.comp_hasDerivAt 0 hline
  have hconst : HasDerivAt (θ ∘ line) 0 0 := by
    apply (hasDerivAt_const (0 : ℝ) (θ p)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    have ht' : (-1 : ℝ) < t := ht
    have hscale : 0 < 1 + t := by linarith only [ht']
    have hrad : (line t).1 = (1 + t) • p.1 := by
      change p.1 + t • p.1 = _
      rw [add_smul, one_smul]
    change (line t).1 i / ‖(line t).1‖ = p.1 i / ‖p.1‖
    rw [hrad, norm_smul, Real.norm_eq_abs, abs_of_pos hscale]
    change ((1 + t) * p.1 i) / ((1 + t) * ‖p.1‖) = p.1 i / ‖p.1‖
    field_simp [hscale.ne', hnorm.ne']
  have hzero : fderiv ℝ θ p v = 0 := hcomp.deriv.symm.trans hconst.deriv

  let basisDir (j : Fin k) : Vec k × Vec n := (EuclideanSpace.single j 1, 0)
  have hsum : (∑ j : Fin k, p.1 j • basisDir j) = v := by
    apply Prod.ext
    · ext l
      change ((coord l).comp fst) (∑ j : Fin k, p.1 j • basisDir j) = p.1 l
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
      change (∑ j : Fin k, p.1 j * (EuclideanSpace.single j (1 : ℝ)) l) = p.1 l
      rw [Finset.sum_eq_single l]
      · simp [EuclideanSpace.single, PiLp.single_apply, Pi.single_apply]
      · intro j _ hj
        simp [EuclideanSpace.single, PiLp.single_apply, Pi.single_apply, hj, Ne.symm hj]
      · simp
    · let snd := ContinuousLinearMap.snd ℝ (Vec k) (Vec n)
      change snd (∑ j : Fin k, p.1 j • basisDir j) = 0
      rw [map_sum]
      simp only [map_smul]
      change (∑ j : Fin k, p.1 j • (0 : Vec n)) = 0
      simp only [smul_zero, Finset.sum_const_zero]
  rw [← hsum, map_sum] at hzero
  simp only [map_smul, smul_eq_mul] at hzero
  change (∑ j : Fin k, (p.1 j / ‖p.1‖) * fderiv ℝ θ p (basisDir j)) = 0
  calc
    _ = (∑ j : Fin k, p.1 j * fderiv ℝ θ p (basisDir j)) / ‖p.1‖ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by rw [hzero, zero_div]

end Schauder
