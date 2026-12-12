import Schauder.Analyticity.ProjectedSystem.AreaVariation.HausdorffAreaLinear
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartAreaDistortion

/-! # A quantitative mass budget for an already-known graphical patch -/

namespace Schauder.Analyticity

open MeasureTheory Metric Set
open scoped ENNReal NNReal

variable {N D : ℕ}

/-- A chart whose chords are within a factor `L` of Euclidean chords contributes
at least `L⁻²ᴺ` times the flat mass of an ambient ball. The source ball must
contain the radius divided by `L`. This bound counts only the given chart image. -/
theorem lower_graphChart_ball_mass_of_chord_distortion
    {μ : Measure (Vec D)} {S : Set (Vec D)} (hμ : μ = (hausdorffArea N).restrict S)
    (f : Vec N → Vec D) (I : Vec N →ₗᵢ[ℝ] Vec D) (p : Vec N) {a R : ℝ} (hR : 0 < R)
    {L : ℝ≥0} (hL : 0 < L) (hRa : R / (L : ℝ) ≤ a) (hS : f '' ball p a ⊆ S)
    (hUpper : ∀ u ∈ ball p a, ∀ v ∈ ball p a, dist (f u) (f v) ≤ (L : ℝ) * dist u v)
    (hLower : ∀ u ∈ ball p a, ∀ v ∈ ball p a, dist u v ≤ (L : ℝ) * dist (f u) (f v)) :
    (((L : ℝ≥0∞) ^ N)⁻¹) ^ 2 * volume (ball (0 : Vec N) R) ≤ μ (ball (f p) R) := by
  let r := R / (L : ℝ)
  let U := ball p r
  let C := (L : ℝ≥0∞) ^ N
  have hL' : 0 < (L : ℝ) := hL
  have hr : 0 < r := div_pos hR hL'
  have hC₀ : C ≠ 0 := pow_ne_zero N (ENNReal.coe_ne_zero.mpr hL.ne')
  have hCf : C ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hSub : U ⊆ ball p a := ball_subset_ball hRa
  have hp : p ∈ ball p a := mem_ball_self (hr.trans_le hRa)
  have hImage : f '' U ⊆ ball (f p) R ∩ S := by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨mem_ball.mpr ((hUpper u (hSub hu) p hp).trans_lt ?_),hS ⟨u,hSub hu,rfl⟩⟩
    have h := (lt_div_iff₀ hL').mp (mem_ball.mp hu)
    simpa only [mul_comm] using h
  have hMass : volume U ≤ C * μ (ball (f p) R) := by
    rw [← hausdorffArea_image_isometry I.isometry, hμ, Measure.restrict_apply measurableSet_ball]
    refine (hausdorffArea_image_le_of_dist_le N I f U L (fun u hu v hv => ?_)).trans ?_
    · rw [I.isometry.dist_eq]
      exact hLower u (hSub hu) v (hSub hv)
    · exact mul_le_mul' le_rfl (measure_mono hImage)
  have hScale (s : ℝ) (hs : 0 < s) : volume (ball (0 : Vec N) s) =
      ENNReal.ofReal s ^ N * volume (ball (0 : Vec N) 1) := by
    have h := Measure.addHaar_ball_of_pos (volume : Measure (Vec N)) (0 : Vec N) hs
    rw [show Module.finrank ℝ (Vec N) = N by simp [Vec], ENNReal.ofReal_pow hs.le] at h
    exact h
  have hScaleU : volume U = C⁻¹ * volume (ball (0 : Vec N) R) := by
    change volume (ball p r) = _
    rw [Measure.addHaar_ball_center, hScale r hr, hScale R hR]
    rw [show r = R / (L : ℝ) from rfl, ENNReal.ofReal_div_of_pos hL', ENNReal.ofReal_coe_nnreal,
      div_eq_mul_inv, mul_pow]
    simp only [C, ENNReal.inv_pow]
    ac_rfl
  rw [hScaleU] at hMass
  calc
    _ = C⁻¹ * (C⁻¹ * volume (ball (0 : Vec N) R)) := by rw [pow_two, mul_assoc]
    _ ≤ C⁻¹ * (C * μ (ball (f p) R)) := mul_le_mul' le_rfl hMass
    _ = _ := ENNReal.inv_mul_cancel_left hC₀ hCf

end Schauder.Analyticity
