module

public import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
public import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff

/-! Dyadic low-pass localization and recovery in tempered distributions. -/

public section

namespace Schauder

open Filter Metric
open scoped FourierTransform SchwartzMap Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The dilated smooth cutoff `χ(ξ/2^j)`. -/
@[expose] noncomputable def exceptionalFrequencyCutoff (χ : ContDiffBump (0 : V))
    (j : ℕ) : 𝓢(V, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun ξ ↦ (χ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ))
    ((χ.hasCompactSupport.comp_smul (inv_ne_zero (by positivity : (2 : ℝ) ^ j ≠ 0))).comp_left
      Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp (contDiff_const_smul _)))

theorem exceptionalFrequencyCutoff_apply (χ : ContDiffBump (0 : V)) (j : ℕ) (ξ : V) :
    exceptionalFrequencyCutoff χ j ξ = (χ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ) := rfl

variable [MeasurableSpace V] [BorelSpace V]

/-- The Fourier transform of the localized distribution is supported on the cutoff ball. -/
theorem isVanishingOn_fourier_exceptionalFrequencyCutoff (χ : ContDiffBump (0 : V))
    (j : ℕ) (u : 𝓢'(V, ℂ)) :
    Distribution.IsVanishingOn
      (𝓕 (TemperedDistribution.fourierMultiplierCLM ℂ (exceptionalFrequencyCutoff χ j) u)
        : 𝓢'(V, ℂ)) (closedBall 0 ((2 : ℝ) ^ j * χ.rOut))ᶜ := by
  refine TemperedDistribution.isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) u
  change ξ ∉ closedBall (0 : V) ((2 : ℝ) ^ j * χ.rOut) at hξ
  rw [mem_closedBall_zero_iff, not_le] at hξ
  have hscale : 0 < (2 : ℝ) ^ j := by positivity
  have hout : ((2 : ℝ) ^ j)⁻¹ • ξ ∉ ball (0 : V) χ.rOut := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hscale),
      inv_mul_lt_iff₀ hscale]
    exact not_lt.mpr hξ.le
  rw [exceptionalFrequencyCutoff_apply, show χ (((2 : ℝ) ^ j)⁻¹ • ξ) = 0 from by
    rw [← χ.support_eq] at hout
    exact Function.notMem_support.mp hout, Complex.ofReal_zero]

/-- Localized distributions converge against every Schwartz test as the cutoff grows. -/
theorem tendsto_exceptionalFrequencyCutoff_apply (χ : ContDiffBump (0 : V))
    (u : 𝓢'(V, ℂ)) (ψ : 𝓢(V, ℂ)) :
    Tendsto (fun j : ℕ ↦ TemperedDistribution.fourierMultiplierCLM ℂ
      (exceptionalFrequencyCutoff χ j) u ψ) atTop (𝓝 (u ψ)) := by
  have hcoe (j : ℕ) : ⇑(exceptionalFrequencyCutoff χ j) =
      fun ξ ↦ (χ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ) :=
    funext (exceptionalFrequencyCutoff_apply χ j)
  have ht : Tendsto (fun j : ℕ ↦ SchwartzMap.smulLeftCLM ℂ
      (exceptionalFrequencyCutoff χ j) (𝓕⁻ ψ)) atTop (𝓝 (𝓕⁻ ψ)) := by
    simp_rw [hcoe]
    exact SchwartzMap.tendsto_smulLeftCLM_contDiffBump_two_pow χ (𝓕⁻ ψ)
  have hc : Continuous (fun η : 𝓢(V, ℂ) ↦ u (𝓕 η)) :=
    u.continuous.comp (FourierTransform.continuous_fourier : Continuous (𝓕 : 𝓢(V, ℂ) → 𝓢(V, ℂ)))
  have h := hc.continuousAt.tendsto.comp ht
  rw [show u (𝓕 (𝓕⁻ ψ)) = u ψ from congrArg u (FourierTransform.fourier_fourierInv_eq ψ)] at h
  exact h.congr fun j ↦ (TemperedDistribution.fourierMultiplierCLM_apply_apply _ _ _).symm

/-- An entire family of vanishing frequency localizations determines the zero distribution. -/
theorem eq_zero_of_exceptionalFrequencyCutoff_eq_zero (χ : ContDiffBump (0 : V))
    (u : 𝓢'(V, ℂ))
    (h : ∀ j : ℕ, TemperedDistribution.fourierMultiplierCLM ℂ
      (exceptionalFrequencyCutoff χ j) u = 0) : u = 0 := by
  ext1 ψ
  have ht := tendsto_exceptionalFrequencyCutoff_apply χ u ψ
  rw [show (fun j : ℕ ↦
    TemperedDistribution.fourierMultiplierCLM ℂ (exceptionalFrequencyCutoff χ j) u ψ) =
      (fun _ ↦ 0) from funext fun j ↦ by rw [h j, _root_.zero_apply]] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end Schauder
