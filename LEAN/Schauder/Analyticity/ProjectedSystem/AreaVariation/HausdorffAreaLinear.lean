import Schauder.Analyticity.Foundations.ModelCone.Varifold
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Normalization of the Hausdorff area of a Euclidean plane -/

namespace Schauder.Analyticity

open MeasureTheory Metric Set
open scoped ENNReal

/-- The normalization specified by the reference unit ball gives ordinary
Euclidean volume in dimension N, including the zero-dimensional case. -/
theorem hausdorffArea_self (N : ℕ) : (hausdorffArea N : Measure (Vec N)) = volume := by
  let h : Measure (Vec N) := μH[(N : ℝ)]
  let S := ball (0 : Vec N) 1
  have hd : Module.finrank ℝ (Vec N) = N := by simp [Vec]
  let _ : h.IsAddHaarMeasure := by
    dsimp only [h]
    rw [← hd]
    infer_instance
  let c := Measure.addHaarScalarFactor (volume : Measure (Vec N)) h
  have he : (volume : Measure (Vec N)) = c • h := Measure.isAddLeftInvariant_eq_smul _ _
  have hS₀ : h S ≠ 0 := (measure_ball_pos h (0 : Vec N) zero_lt_one).ne'
  have hSTop : h S ≠ ∞ := measure_ball_ne_top
  have hval : volume S = (c : ℝ≥0∞)*h S := by rw [he]; rfl
  change (volume S / h S) • h = volume
  rw [hval,ENNReal.mul_div_cancel_right hS₀ hSTop,he]
  rfl

/-- The ambient normalized Hausdorff area of a subset of an isometrically
embedded N-plane agrees with its source volume, without a measurability
condition on the subset. -/
theorem hausdorffArea_image_isometry {N D : ℕ} {f : Vec N → Vec D} (hf : Isometry f)
    (S : Set (Vec N)) : hausdorffArea N (f '' S) = volume S := by
  rw [← hausdorffArea_self N]
  simp only [hausdorffArea,smul_apply,smul_eq_mul,hf.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg N))]

/-- Volume on an isometric Euclidean chart pushes to the ambient Hausdorff
area restricted to its affine plane. -/
theorem map_volume_isometry_eq_hausdorffArea_restrict {N D : ℕ} {f : Vec N → Vec D} (hf : Isometry f) :
    (volume : Measure (Vec N)).map f = (hausdorffArea N).restrict (range f) := by
  ext S hS
  rw [Measure.map_apply hf.continuous.measurable hS,Measure.restrict_apply hS,
    ← hausdorffArea_image_isometry hf, image_preimage_eq_inter_range]

end Schauder.Analyticity
