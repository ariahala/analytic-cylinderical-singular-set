import Schauder.PDE.Radial.Cutoff.RadialLogCutoffLaplacianError
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set

namespace Schauder

/-- The logarithmic cutoff's radial Laplacian is integrable on the product
cylinder, with the same inverse-logarithmic rate as on the radial ball. -/
theorem integrableOn_radialLogCutoff_laplacian_prod_and_bound
    (k n : ℕ) (hk : 2 ≤ k) :
    let D := Metric.ball (0 : Vec k) 1 ×ˢ Metric.ball (0 : Vec n) 1
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      let E : Vec k × Vec n → ℝ := fun p =>
        if p.1 = 0 then 0 else
          deriv (deriv (radialLogCutoff L)) ‖p.1‖ +
            ((k : ℝ) - 1) / ‖p.1‖ * deriv (radialLogCutoff L) ‖p.1‖
      IntegrableOn E D ∧ (∫ p in D, |E p|) ≤ C / L := by
  intro D
  let B := Metric.ball (0 : Vec k) 1
  let T := Metric.ball (0 : Vec n) 1
  let μ : Measure (Vec k) := volume.restrict B
  let ν : Measure (Vec n) := volume.restrict T
  have hTfin : (volume : Measure (Vec n)) T < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : Vec n) 1).measure_lt_top
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hTfin.ne
  have hμν : (volume : Measure (Vec k × Vec n)).restrict D = μ.prod ν := by
    change ((volume : Measure (Vec k)).prod (volume : Measure (Vec n))).restrict
      (B ×ˢ T) = μ.prod ν
    exact (Measure.prod_restrict B T).symm
  obtain ⟨C, hC, hbound⟩ := integrableOn_radialLogCutoff_laplacian_and_bound k hk
  let m := ν.real univ
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  refine ⟨m * C, mul_nonneg hm hC, fun L hL => ?_⟩
  let f : Vec k → ℝ := fun x =>
    if x = 0 then 0 else
      deriv (deriv (radialLogCutoff L)) ‖x‖ +
        ((k : ℝ) - 1) / ‖x‖ * deriv (radialLogCutoff L) ‖x‖
  obtain ⟨hf, hb⟩ := hbound L hL
  change Integrable (fun p : Vec k × Vec n => f p.1) (volume.restrict D) ∧
    (∫ p in D, |f p.1|) ≤ m * C / L
  rw [hμν]
  refine ⟨(show Integrable f μ from hf).comp_fst ν, ?_⟩
  calc
    (∫ p, |f p.1| ∂μ.prod ν) = m * ∫ x, |f x| ∂μ := by
      simpa only [m, smul_eq_mul] using
        (integral_fun_fst (μ := μ) (ν := ν) (fun x => |f x|))
    _ ≤ m * (C / L) := mul_le_mul_of_nonneg_left hb hm
    _ = m * C / L := (mul_div_assoc m C L).symm

end Schauder
