import Schauder.PDE.Radial.Lifting.RadialLiftSourceIntegrability
import Schauder.PDE.Heat.Convolution.BoundedSourceKernelIntegral

namespace Schauder

open MeasureTheory

/-- An inverse-radius bound on an axis tube gives an integral bound of order
`ε ^ (k - 1)`. -/
theorem integrable_and_abs_integral_le_radialAxisTube
    (k n : ℕ) (hk : 2 ≤ k) (ε R M : ℝ) (hε : 0 < ε) (hR : 0 < R)
    (hM : 0 ≤ M) (q : Vec k × Vec n → ℝ) :
    let μ : Measure (Vec k × Vec n) := volume.prod volume
    let T := Metric.ball (0 : Vec k) (2 * ε) ×ˢ Metric.ball (0 : Vec n) R
    AEStronglyMeasurable q μ →
    (∀ᵐ p ∂μ, |q p| ≤ T.indicator (fun _ => M / ε) p) →
    Integrable q μ ∧
      |∫ p, q p ∂μ| ≤
        M * 2 ^ k * (volume (Metric.ball (0 : Vec k) 1)).toReal *
          (volume (Metric.ball (0 : Vec n) R)).toReal * ε ^ (k - 1) := by
  intro μ T hq hbound
  have hk₀ : k ≠ 0 := by omega
  let i : Fin k := ⟨0, Nat.pos_of_ne_zero hk₀⟩
  letI : Nonempty (Fin k) := ⟨i⟩
  letI : Nontrivial (Vec k) := by
    first
    | infer_instance
    | exact ⟨⟨(EuclideanSpace.basisFun (Fin k) ℝ) i, 0,
        (EuclideanSpace.basisFun (Fin k) ℝ).ne_zero i⟩⟩
  have hdim : Module.finrank ℝ (Vec k) = k := by
    first
    | simp [Vec]
    | rw [← (EuclideanSpace.basisFun (Fin k) ℝ).card_eq_finrank]
      simp
  have hscale :
      volume (Metric.ball (0 : Vec k) (2 * ε)) =
        ENNReal.ofReal ((2 * ε) ^ k) * volume (Metric.ball (0 : Vec k) 1) := by
    simpa only [hdim] using
      (volume : Measure (Vec k)).addHaar_ball (0 : Vec k)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε.le)
  have hprod :
      μ T = volume (Metric.ball (0 : Vec k) (2 * ε)) *
        volume (Metric.ball (0 : Vec n) R) :=
    Measure.prod_prod _ _
  have hball (j : ℕ) (r : ℝ) : volume (Metric.ball (0 : Vec j) r) < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : Vec j) r).measure_lt_top
  have hfinite : μ T < ⊤ := by
    rw [hprod]
    exact lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top (hball k (2 * ε)).ne (hball n R).ne)
  have hμreal :
      (μ T).toReal = (2 * ε) ^ k * (volume (Metric.ball (0 : Vec k) 1)).toReal *
        (volume (Metric.ball (0 : Vec n) R)).toReal := by
    rw [hprod, hscale, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hT : MeasurableSet T :=
    Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet
  let g : Vec k × Vec n → ℝ := T.indicator (fun _ => M / ε)
  letI : IsFiniteMeasure (μ.restrict T) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfinite⟩
  have hg : Integrable g μ :=
    (integrable_indicator_iff hT).2 (integrable_const (M / ε))
  have hnorm : ∀ᵐ p ∂μ, ‖q p‖ ≤ g p := by
    simpa only [g, Real.norm_eq_abs] using hbound
  refine ⟨hg.mono' hq hnorm, ?_⟩
  have hepow : ε ^ k = ε ^ (k - 1) * ε := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  calc
    |∫ p, q p ∂μ| ≤ ∫ p, g p ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le hg hnorm
    _ = (μ T).toReal * (M / ε) := by
      change (∫ p, T.indicator (fun _ => M / ε) p ∂μ) = _
      rw [integral_indicator hT, integral_const]
      change ((μ.restrict T) Set.univ).toReal * (M / ε) = _
      rw [Measure.restrict_apply_univ]
    _ = M * 2 ^ k * (volume (Metric.ball (0 : Vec k) 1)).toReal *
        (volume (Metric.ball (0 : Vec n) R)).toReal * ε ^ (k - 1) := by
      rw [hμreal, mul_pow, hepow]
      field_simp [hε.ne'] <;> ring

end Schauder
