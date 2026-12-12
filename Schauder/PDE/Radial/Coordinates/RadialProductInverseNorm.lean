import Schauder.PDE.Radial.Flux.RadialFluxHyperplaneRemoval

open Set Filter MeasureTheory
open scoped NNReal Interval BigOperators

namespace Schauder

theorem integrableOn_inv_norm_radial_product_unit
    (k n : ℕ) (hk : 2 ≤ k) :
    IntegrableOn (fun p : Vec k × Vec n => ‖p.1‖⁻¹)
      (Metric.ball (0 : Vec k) 1 ×ˢ Metric.ball (0 : Vec n) 1) := by
  have hdim : Module.finrank ℝ (Vec k) = k := by simp [Vec]
  have hrad : IntegrableOn (fun x : Vec k => ‖x‖⁻¹)
      (Metric.ball (0 : Vec k) 1) := by
    have hle : 1 ≤ Module.finrank ℝ (Vec k) := by omega
    have hlt : (1 : ℝ) < Module.finrank ℝ (Vec k) := by
      rw [hdim]
      exact_mod_cast (show 1 < k by omega)
    refine integrableOn_ball_of_norm_le_rpow (α := 1) (C := 1) hle hlt ?_ ?_
    · exact Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), Real.rpow_neg_one, one_mul]
    · exact continuous_norm.measurable.inv.aestronglyMeasurable
  letI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec n) 1)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono Metric.ball_subset_closedBall).trans_lt
        (isCompact_closedBall (0 : Vec n) 1).measure_lt_top⟩
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hrad.comp_fst (volume.restrict (Metric.ball (0 : Vec n) 1))

end Schauder
