import Schauder.PDE.Radial.Flux.RadialFluxCoordinateDivergence
import Schauder.PDE.Radial.Flux.RadialFluxWeakSlice
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod

namespace Schauder

open MeasureTheory

/-- Integration by parts in the real coordinate, with almost-everywhere slicing
and a common support interval for the scalar test and its derivative. -/
theorem integral_partial_flux_mul_test_eq_neg
    {Q F : Type*} [MeasurableSpace Q] (ν : Measure Q) [SigmaFinite ν]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (B D : ℝ × Q → F) (φ ψ : ℝ × Q → ℝ)
    (hφD : Integrable (fun z => φ z • D z) (volume.prod ν))
    (hψB : Integrable (fun z => ψ z • B z) (volume.prod ν))
    (hline : ∃ R : ℝ, 0 < R ∧ ∀ᵐ q ∂ν,
      (∀ t : ℝ, R ≤ |t| → φ (t, q) = 0 ∧ ψ (t, q) = 0) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => B (s, q)) (D (t, q)) t ∧
        HasDerivAt (fun s : ℝ => φ (s, q)) (ψ (t, q)) t)) :
    (∫ z, φ z • D z ∂(volume.prod ν)) =
      -(∫ z, ψ z • B z ∂(volume.prod ν)) := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨R, hR, hline⟩ := hline
  let f (z : ℝ × Q) : F := φ z • D z
  let g (z : ℝ × Q) : F := ψ z • B z
  have hf : Integrable f (volume.prod ν) := hφD
  have hg : Integrable g (volume.prod ν) := hψB
  have hfg : Integrable (fun z => f z + g z) (volume.prod ν) := hf.add hg
  have hab : -R ≤ R := (neg_nonpos.mpr hR.le).trans hR.le
  have hslice : ∀ᵐ q ∂ν, (∫ t, f (t, q) + g (t, q)) = 0 := by
    filter_upwards [hline, hfg.prod_left_ae] with q hq hi
    obtain ⟨hsupport, hdiff⟩ := hq
    let A (t : ℝ) : F := f (t, q) + g (t, q)
    have hiA : Integrable A volume := hi
    have hderiv (t : ℝ) :
        HasDerivAt (fun s : ℝ => φ (s, q) • B (s, q)) (A t) t := by
      obtain ⟨hB, hφ⟩ := hdiff t
      change HasDerivAt ((fun s : ℝ => φ (s, q)) • (fun s : ℝ => B (s, q)))
        (φ (t, q) • D (t, q) + ψ (t, q) • B (t, q)) t
      simpa only [add_comm] using hφ.smul hB
    have hleft : φ (-R, q) = 0 :=
      (hsupport (-R) (by rw [abs_neg, abs_of_pos hR])).1
    have hright : φ (R, q) = 0 :=
      (hsupport R (by rw [abs_of_pos hR])).1
    have hout (t : ℝ) (ht : t ∉ Set.Ioc (-R) R) : A t = 0 := by
      have htR : R ≤ |t| := by
        apply le_of_not_gt
        intro h
        obtain ⟨hl, hu⟩ := abs_lt.mp h
        exact ht ⟨hl, hu.le⟩
      obtain ⟨hφ, hψ⟩ := hsupport t htR
      simp only [A, f, g, hφ, hψ, zero_smul, add_zero]
    change (∫ t, A t) = 0
    calc
      (∫ t, A t) = ∫ t in Set.Ioc (-R) R, A t := by
        rw [← integral_indicator measurableSet_Ioc]
        apply integral_congr_ae
        filter_upwards with t
        by_cases ht : t ∈ Set.Ioc (-R) R
        · simp [Set.indicator, ht]
        · simp [Set.indicator, ht, hout t ht]
      _ = ∫ t in -R..R, A t := (intervalIntegral.integral_of_le hab).symm
      _ = φ (R, q) • B (R, q) - φ (-R, q) • B (-R, q) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => hderiv t) hiA.intervalIntegrable
      _ = 0 := by simp only [hleft, hright, zero_smul, sub_zero]
  have hzero : (∫ z, f z + g z ∂(volume.prod ν)) = 0 := by
    rw [integral_prod_symm _ hfg]
    calc
      _ = ∫ _q, (0 : F) ∂ν := integral_congr_ae hslice
      _ = 0 := integral_zero _ _
  rw [integral_add hf hg] at hzero
  change (∫ z, f z ∂(volume.prod ν)) = -(∫ z, g z ∂(volume.prod ν))
  simpa only [add_sub_cancel_right, zero_sub] using
    congrArg (fun x : F => x - (∫ z, g z ∂(volume.prod ν))) hzero

end Schauder
