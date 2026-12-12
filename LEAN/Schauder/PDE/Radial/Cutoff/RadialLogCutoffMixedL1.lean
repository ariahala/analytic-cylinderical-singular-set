import Schauder.Basic
import Schauder.PDE.Radial.Cutoff.RadialLogCutoffGradientL1
import Schauder.Analysis.Calculus.CutoffLaplacianProduct

namespace Schauder

open MeasureTheory
open scoped BigOperators

/-- The mixed term in the cutoff product rule is controlled in `L¹` by the
cutoff gradient, with a dimension factor from the input directions only. -/
theorem integrableOn_and_integral_norm_le_cutoff_mixed_error
    {d q : ℕ} (S : Set (Vec d)) (e : Fin d → Vec d) (he : ∀ i, ‖e i‖ ≤ 1)
    (χ φ : Vec d → ℝ) (hχ : ContDiff ℝ 1 χ) (hφ : ContDiff ℝ 1 φ)
    (u : Vec d → Vec q) (hu : AEStronglyMeasurable u (volume.restrict S))
    (M B : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (huM : ∀ᵐ x ∂(volume.restrict S), ‖u x‖ ≤ M)
    (hφB : ∀ᵐ x ∂(volume.restrict S), ‖fderiv ℝ φ x‖ ≤ B)
    (hχint : IntegrableOn (fun x => ‖fderiv ℝ χ x‖) S) :
    let E := fun x : Vec d =>
      ((2 : ℝ) * ∑ i : Fin d, fderiv ℝ χ x (e i) * fderiv ℝ φ x (e i)) • u x
    IntegrableOn E S ∧
      (∫ x in S, ‖E x‖) ≤ (2 * (d : ℝ) * M * B) * (∫ x in S, ‖fderiv ℝ χ x‖) := by
  intro E
  let a : Vec d → ℝ := fun x =>
    2 * ∑ i : Fin d, fderiv ℝ χ x (e i) * fderiv ℝ φ x (e i)
  have hdir (T : Vec d →L[ℝ] ℝ) (i : Fin d) : ‖T (e i)‖ ≤ ‖T‖ := by
    calc
      ‖T (e i)‖ ≤ ‖T‖ * ‖e i‖ := T.le_opNorm _
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left (he i) (norm_nonneg _)
      _ = ‖T‖ := mul_one _
  have hbound : ∀ᵐ x ∂(volume.restrict S),
      ‖E x‖ ≤ (2 * (d : ℝ) * M * B) * ‖fderiv ℝ χ x‖ := by
    filter_upwards [huM, hφB] with x hxM hxB
    let b : Fin d → ℝ := fun i => fderiv ℝ χ x (e i) * fderiv ℝ φ x (e i)
    have hb (i : Fin d) : ‖b i‖ ≤ ‖fderiv ℝ χ x‖ * B := by
      dsimp only [b]
      rw [norm_mul]
      exact mul_le_mul (hdir (fderiv ℝ χ x) i) ((hdir (fderiv ℝ φ x) i).trans hxB)
        (norm_nonneg _) (norm_nonneg _)
    have hsum : ‖∑ i : Fin d, b i‖ ≤ (d : ℝ) * (‖fderiv ℝ χ x‖ * B) := by
      calc
        ‖∑ i : Fin d, b i‖ ≤ ∑ i : Fin d, ‖b i‖ := by
          first
          | exact norm_sum_le _ _
          | exact Finset.norm_sum_le _ _
        _ ≤ ∑ _i : Fin d, ‖fderiv ℝ χ x‖ * B :=
          Finset.sum_le_sum (fun i _ => hb i)
        _ = (d : ℝ) * (‖fderiv ℝ χ x‖ * B) := by
          simp [nsmul_eq_mul]
    change ‖((2 : ℝ) * ∑ i : Fin d, b i) • u x‖ ≤ _
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 * ‖∑ i : Fin d, b i‖ * ‖u x‖
          ≤ (2 * ((d : ℝ) * (‖fderiv ℝ χ x‖ * B))) * M :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum (by norm_num)) hxM
          (norm_nonneg _) (by positivity)
      _ = (2 * (d : ℝ) * M * B) * ‖fderiv ℝ χ x‖ := by ring
  have hχ' : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv one_ne_zero
  have hφ' : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hterm (i : Fin d) :
      Continuous (fun x => fderiv ℝ χ x (e i) * fderiv ℝ φ x (e i)) :=
    (hχ'.clm_apply continuous_const).mul (hφ'.clm_apply continuous_const)
  have hsumCont :
      Continuous (fun x => ∑ i : Fin d, fderiv ℝ χ x (e i) * fderiv ℝ φ x (e i)) := by
    first
    | exact continuous_finset_sum _ (fun i _ => hterm i)
    | exact continuous_finsetSum _ (fun i _ => hterm i)
  have ha : Continuous a := continuous_const.mul hsumCont
  have hEm : AEStronglyMeasurable E (volume.restrict S) := by
    change AEStronglyMeasurable (fun x => a x • u x) (volume.restrict S)
    exact ha.aestronglyMeasurable.smul hu
  have hmajor : IntegrableOn (fun x => (2 * (d : ℝ) * M * B) * ‖fderiv ℝ χ x‖) S :=
    hχint.const_mul _
  have hEint : IntegrableOn E S := hmajor.mono' hEm hbound
  refine ⟨hEint, ?_⟩
  calc
    (∫ x in S, ‖E x‖) ≤ ∫ x in S, (2 * (d : ℝ) * M * B) * ‖fderiv ℝ χ x‖ :=
      integral_mono_ae hEint.norm hmajor hbound
    _ = (2 * (d : ℝ) * M * B) * (∫ x in S, ‖fderiv ℝ χ x‖) := by
      rw [integral_const_mul]

end Schauder
