module

public import Schauder.Estimates.Exceptional.ExceptionalFrequencyBernstein
public import Schauder.Estimates.Exceptional.ExceptionalFrequencyCutoff
public import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-! Convolution realizations of a low-pass truncation and its tangential Laplacian. -/

public section

namespace Schauder

open MeasureTheory ContinuousLinearMap FourierTransform
open scoped ENNReal FourierTransform Laplacian Convolution SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private theorem laplacian_fourierMultiplierCLM_schwartz_eq (σ : 𝓢(V, ℂ)) (u : 𝓢'(V, ℂ)) :
    Δ (TemperedDistribution.fourierMultiplierCLM ℂ σ u) =
      TemperedDistribution.fourierMultiplierCLM ℂ (𝓕 (Δ (𝓕⁻ σ)) : 𝓢(V, ℂ)) u := by
  have hnorm : (fun ξ : V ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_norm_sq V)
  rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply σ.hasTemperateGrowth hnorm]
  rw [← Complex.coe_smul (-(2 * Real.pi) ^ 2)]
  have hmul : ((⇑σ : V → ℂ) * (fun ξ : V ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ))).HasTemperateGrowth :=
    σ.hasTemperateGrowth.mul hnorm
  have hsmul := congrArg (fun T : 𝓢'(V, ℂ) →L[ℂ] 𝓢'(V, ℂ) ↦ T u)
    (TemperedDistribution.fourierMultiplierCLM_smul (F := ℂ) hmul
      ((-(2 * Real.pi) ^ 2 : ℝ) : ℂ))
  simp only [smul_apply] at hsmul
  rw [← hsmul]
  apply congrArg (fun g : V → ℂ ↦ TemperedDistribution.fourierMultiplierCLM ℂ g u)
  funext ξ
  change ((-(2 * Real.pi) ^ 2 : ℝ) : ℂ) * (σ ξ * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) =
    (𝓕 (Δ (𝓕⁻ σ))) ξ
  rw [SchwartzMap.fourier_laplacian_apply, fourier_fourierInv_eq,
    RCLike.real_smul_eq_coe_mul (K := ℂ)]
  simp only [RCLike.ofReal_mul]
  simp only [RCLike.ofReal_eq_complex_ofReal]
  rw [mul_comm (σ ξ), ← mul_assoc]

/-- The low-pass truncation and its tangential Laplacian have convolution representatives.
Their essential supremum norms satisfy the scale-two Bernstein inequality. -/
theorem exists_exceptionalFrequency_convolution_Linfty (χ : ContDiffBump (0 : V)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j : ℕ) (f : Lp ℂ ∞ (volume : Measure V)),
        let σ := exceptionalFrequencyCutoff χ j
        let K : 𝓢(V, ℂ) := 𝓕⁻ σ
        ∃ u g : Lp ℂ ∞ (volume : Measure V),
          TemperedDistribution.fourierMultiplierCLM ℂ σ (f : 𝓢'(V, ℂ)) = u ∧
          Δ (u : 𝓢'(V, ℂ)) = g ∧
          u =ᵐ[volume] (K : V → ℂ) ⋆[lsmul ℂ ℂ] (f : V → ℂ) ∧
          g =ᵐ[volume] (Δ K : 𝓢(V, ℂ)) ⋆[lsmul ℂ ℂ] (f : V → ℂ) ∧
          ‖g‖ ≤ C * ((2 : ℝ) ^ j * χ.rOut) ^ 2 * ‖u‖ := by
  obtain ⟨C, hC, hLap⟩ := exists_exceptionalFrequency_laplacian_Linfty V
  refine ⟨C, hC, ?_⟩
  intro j f σ K
  obtain ⟨u, hu, -⟩ := TemperedDistribution.exists_fourierMultiplierCLM_eq_and_norm_le σ f
  have hband := isVanishingOn_fourier_exceptionalFrequencyCutoff χ j (f : 𝓢'(V, ℂ))
  change Distribution.IsVanishingOn
    (𝓕 (TemperedDistribution.fourierMultiplierCLM ℂ σ (f : 𝓢'(V, ℂ))) : 𝓢'(V, ℂ))
    (Metric.closedBall 0 ((2 : ℝ) ^ j * χ.rOut))ᶜ at hband
  rw [hu] at hband
  obtain ⟨g, hg, hgn⟩ := hLap (show 0 < (2 : ℝ) ^ j * χ.rOut by
    exact mul_pos (by positivity) χ.rOut_pos) u hband
  refine ⟨u, g, hu, hg, ?_, ?_, hgn⟩
  · simpa only [K, SchwartzMap.fourierInv_coe] using
      TemperedDistribution.ae_eq_fourierInv_convolution_of_fourierMultiplierCLM_eq hu
  · have h := (laplacian_fourierMultiplierCLM_schwartz_eq σ (f : 𝓢'(V, ℂ))).symm
    rw [hu, hg] at h
    have h' := TemperedDistribution.ae_eq_fourierInv_convolution_of_fourierMultiplierCLM_eq h
    rw [← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq] at h'
    exact h'

end Schauder
