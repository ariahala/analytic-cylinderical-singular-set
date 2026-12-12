import Schauder.Analysis.Holder.CylinderHolderAlgebra
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalization

/-!
# Tangential difference quotients and weighted test integrability
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped BigOperators ContDiff

/-- Take a forward difference in the spine variables, keeping the radial
coordinate fixed. The difference is divided by the signed step. -/
noncomputable def tangentialDiffQuot {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (t : ℝ) (v : Vec n) (u : Point n → E) (p : Point n) : E :=
  t⁻¹ • (u (spineRescale (t • v) 1 p) - u p)

/-- A bounded continuous cylinder function remains integrable when
multiplied by a weight continuous on the ambient space. -/
theorem integrableOn_mul_of_cylinder_bound {n : ℕ} {R B : ℝ} {u w : Point n → ℝ}
    (hu : ContinuousOn u (cylinder n R))
    (hB : ∀ p ∈ cylinder n R, ‖u p‖ ≤ B) (hw : Continuous w) :
    IntegrableOn (fun p => u p * w p) (cylinder n R) := by
  let K : Set (Point n) := Icc 0 R ×ˢ Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hsub : cylinder n R ⊆ K := by
    intro p hp
    exact ⟨⟨hp.1.1.le, hp.1.2.le⟩, Metric.ball_subset_closedBall hp.2⟩
  have hD : MeasurableSet (cylinder n R) := measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet
  have hvol : volume (cylinder n R) < ⊤ := (measure_mono hsub).trans_lt hK.measure_lt_top
  letI : IsFiniteMeasure (volume.restrict (cylinder n R)) :=
    ⟨by simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter] using hvol⟩
  have hui : IntegrableOn u (cylinder n R) := by
    refine (integrable_const (μ := volume.restrict (cylinder n R)) B).mono'
      (hu.aestronglyMeasurable hD) ?_
    filter_upwards [ae_restrict_mem (μ := volume) hD] with p hp
    exact hB p hp
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
  have hwi : IntegrableOn (fun p => w p • u p) (cylinder n R) := by
    refine hui.bdd_smul C hw.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) hD] with p hp
    exact hC p (hsub hp)
  simpa only [smul_eq_mul, mul_comm] using hwi

/-- The radial weight cancels the singular coefficient of the model test
operator. This gives test-integrand integrability up to the spine for
both low modes with their respective weights. -/
theorem integrableOn_weightedModelTest {n : ℕ} (m : ℕ) (b : ℝ) {R B : ℝ}
    {u φ : Point n → ℝ} (hu : ContinuousOn u (cylinder n R))
    (hB : ∀ p ∈ cylinder n R, ‖u p‖ ≤ B) (hφ : ContDiff ℝ 2 φ) :
    IntegrableOn (fun p => u p *
      (dirDeriv (radialDir n) (dirDeriv (radialDir n) φ) p +
        (b / p.1) * dirDeriv (radialDir n) φ p +
        ∑ i : Fin n, dirDeriv (tangentDir i) (dirDeriv (tangentDir i) φ) p) *
      p.1 ^ (m + 1)) (cylinder n R) := by
  have h₁ (v : Point n) : ContDiff ℝ 1 (dirDeriv v φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have h₂ (v : Point n) : Continuous (dirDeriv v (dirDeriv v φ)) :=
    ((h₁ v).continuous_fderiv one_ne_zero).clm_apply continuous_const
  let Δ (p : Point n) := dirDeriv (radialDir n) (dirDeriv (radialDir n) φ) p +
    ∑ i : Fin n, dirDeriv (tangentDir i) (dirDeriv (tangentDir i) φ) p
  have hΔ : Continuous Δ :=
    (h₂ (radialDir n)).add (continuous_finsetSum _ fun i _ => h₂ (tangentDir i))
  let w (p : Point n) := Δ p * p.1 ^ (m + 1) + b * dirDeriv (radialDir n) φ p * p.1 ^ m
  have hw : Continuous w :=
    (hΔ.mul (continuous_fst.pow _)).add
      ((continuous_const.mul (h₁ (radialDir n)).continuous).mul (continuous_fst.pow _))
  have hD : MeasurableSet (cylinder n R) := measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet
  refine (integrableOn_congr_fun ?_ hD).mpr (integrableOn_mul_of_cylinder_bound hu hB hw)
  intro p hp
  have hr : p.1 ≠ 0 := (show 0 < p.1 from hp.1.1).ne'
  have hcancel : (b / p.1) * dirDeriv (radialDir n) φ p * p.1 ^ (m + 1) =
      b * dirDeriv (radialDir n) φ p * p.1 ^ m := by
    calc
      _ = ((b / p.1) * p.1) * dirDeriv (radialDir n) φ p * p.1 ^ m := by
        rw [pow_succ]
        ring
      _ = _ := by rw [div_mul_cancel₀ _ hr]
  dsimp only [w, Δ]
  rw [← hcancel]
  ring

end Schauder.Analyticity
