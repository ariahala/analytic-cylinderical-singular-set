import Schauder.Basic

namespace Schauder

open Filter MeasureTheory
open scoped NNReal

/-- A signed kernel of integral zero acts on a Hölder function with a bound
given by its absolute Hölder moment. -/
theorem norm_integral_sub_smul_le_holder_moment {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {α K : ℝ≥0}
    {F : Vec n → E} (hα : 0 < α) (hF : HolderWith K α F)
    {κ : Vec n → ℝ} (hκ : MeasureTheory.Integrable κ)
    (hzero : ∫ z, κ z = 0)
    (hm : MeasureTheory.Integrable (fun z => |κ z| * ‖z‖ ^ (α : ℝ)))
    (r : ℝ) (hr : 0 ≤ r) (y : Vec n) :
    ‖∫ z, κ z • F (y - r • z)‖ ≤
      ((K : ℝ) * r ^ (α : ℝ)) * ∫ z, |κ z| * ‖z‖ ^ (α : ℝ) := by
  let A : ℝ := (K : ℝ) * r ^ (α : ℝ)
  have hbound (z : Vec n) :
      ‖κ z • (F (y - r • z) - F y)‖ ≤ A * (|κ z| * ‖z‖ ^ (α : ℝ)) := by
    have hdist : dist (y - r • z) y = r * ‖z‖ := by
      rw [dist_comm, dist_eq_norm, sub_sub_cancel, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hr]
    have hdiff := hF.dist_le (y - r • z) y
    rw [dist_eq_norm, hdist, Real.mul_rpow hr (norm_nonneg z)] at hdiff
    calc
      ‖κ z • (F (y - r • z) - F y)‖ = |κ z| * ‖F (y - r • z) - F y‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |κ z| * ((K : ℝ) * (r ^ (α : ℝ) * ‖z‖ ^ (α : ℝ))) :=
        mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
      _ = A * (|κ z| * ‖z‖ ^ (α : ℝ)) := by
        dsimp only [A]
        ring
  have hshift : Continuous (fun z : Vec n => y - r • z) :=
    continuous_const.sub (continuous_id.const_smul r)
  have hcont : Continuous (fun z : Vec n => F (y - r • z) - F y) :=
    ((hF.continuous hα).comp hshift).sub continuous_const
  have hmajorant : Integrable (fun z => A * (|κ z| * ‖z‖ ^ (α : ℝ))) :=
    hm.const_mul A
  have hdiff : Integrable (fun z => κ z • (F (y - r • z) - F y)) :=
    hmajorant.mono' (hκ.aestronglyMeasurable.smul hcont.aestronglyMeasurable)
      (Eventually.of_forall hbound)
  have hconst : Integrable (fun z => κ z • F y) := hκ.smul_const (F y)
  have hcancel : (∫ z, κ z • F y) = 0 := by
    rw [integral_smul_const, hzero, zero_smul]
  have hsplit : (fun z => κ z • F (y - r • z)) =
      (fun z => κ z • (F (y - r • z) - F y) + κ z • F y) := by
    funext z
    rw [smul_sub, sub_add_cancel]
  have heq : (∫ z, κ z • F (y - r • z)) =
      ∫ z, κ z • (F (y - r • z) - F y) := by
    rw [hsplit, integral_add hdiff hconst, hcancel, add_zero]
  rw [heq]
  calc
    ‖∫ z, κ z • (F (y - r • z) - F y)‖ ≤
        ∫ z, ‖κ z • (F (y - r • z) - F y)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, A * (|κ z| * ‖z‖ ^ (α : ℝ)) :=
      integral_mono_ae hdiff.norm hmajorant (Eventually.of_forall hbound)
    _ = A * ∫ z, |κ z| * ‖z‖ ^ (α : ℝ) := by
      rw [integral_const_mul]

end Schauder
