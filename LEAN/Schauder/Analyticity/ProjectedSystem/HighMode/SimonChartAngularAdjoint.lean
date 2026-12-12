import Schauder.Analyticity.ProjectedSystem.HighMode.SimonFiniteCoverAngularDivergence
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution

/-! # The weak angular adjoint on a Sobolev chart -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Module Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff Distributions LineDeriv

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] {s : ℝ}

private def angularLineDerivative (v : E) : H^{s + 1}(E) →L[ℂ] H^{s}(E) :=
  BesselPotentialSpace.lineDerivCLM (p := 2) (by norm_num) (by simp) v

private theorem hasWeakLineDerivOn_bessel_real (h₀ : 0 ≤ s) (h₁ : 0 ≤ s + 1)
    (v : E) (u : H^{s + 1}(E)) :
    TauCeti.HasWeakLineDerivOn volume ⊤ (fun x => (inclusionLp h₁ u x).re)
      (fun x => (inclusionLp h₀ (angularLineDerivative v u) x).re) v := by
  have hD : ∂_{v} (Lp.toTemperedDistribution (inclusionLp h₁ u)) =
      Lp.toTemperedDistribution (inclusionLp h₀ (angularLineDerivative v u)) := by
    rw [toTemperedDistribution_inclusionLp, toTemperedDistribution_inclusionLp]
    exact (toDistr_lineDerivCLM (by norm_num) (by simp) v u).symm
  exact (TauCeti.hasWeakLineDerivOn_of_lineDerivOp_toTemperedDistribution_eq hD).clm_comp
    Complex.reCLM

/-- A compactly supported smooth chart test pairs with the Sobolev divergence by
integrating the negative derivative of the test against the physical angular flux.
The divergence uses its (L^2) representative, so only the flux order needs
to exceed the chart's point-evaluation threshold. -/
theorem integral_mul_chartBesselDivergence_eq_neg_sum_of_tsupport_subset
    (h₀ : 0 ≤ s) (hs' : finrank ℝ E < 2 * (s + 1)) (h₁ : 0 ≤ s + 1)
    (direction : ι → E) (u : ι → H^{s + 1}(E))
    {Ω : Set E} {flux : ι → E → ℝ}
    (hFlux : ∀ j x, x ∈ Ω → (chartBesselPointEvalL hs' h₁ x (u j)).re = flux j x)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    (∫ x in Ω, φ x * (inclusionLp h₀ (chartBesselDivergenceCLM direction u) x).re) =
      -(∫ x in Ω, ∑ j, fderiv ℝ φ x (direction j) * flux j x) := by
  let ψ : 𝓓((⊤ : Opens E), ℝ) := ⟨φ, hφ, hφc, subset_univ _⟩
  let b (j : ι) (x : E) := (inclusionLp h₁ (u j) x).re
  let db (j : ι) (x : E) := (inclusionLp h₀ (angularLineDerivative (direction j) (u j)) x).re
  let q (x : E) := (inclusionLp h₀ (chartBesselDivergenceCLM direction u) x).re
  have hw (j : ι) : TauCeti.HasWeakLineDerivOn volume ⊤ (b j) (db j) (direction j) :=
    hasWeakLineDerivOn_bessel_real h₀ h₁ (direction j) (u j)
  have hq : q =ᵐ[(volume : Measure E)] fun x => ∑ j, db j x := by
    have hsum : chartBesselDivergenceCLM (s := s) direction u =
        ∑ j, angularLineDerivative (direction j) (u j) := by
      simp only [chartBesselDivergenceCLM, sum_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.proj_apply]
      rfl
    have h := Lp.coeFn_fun_finsetSum Finset.univ
      (fun j => inclusionLp h₀ (angularLineDerivative (direction j) (u j)))
    filter_upwards [h] with x hx
    change (inclusionLp h₀ (chartBesselDivergenceCLM direction u) x).re = _
    rw [hsum, map_sum, hx, Complex.re_sum]
  have hleft (j : ι) : Integrable (fun x => φ x * db j x) :=
    ψ.integrable_smul (hw j).locallyIntegrableOn_deriv
  have hright (j : ι) : Integrable (fun x => fderiv ℝ φ x (direction j) * b j x) :=
    TauCeti.integrable_fderiv_smul_of_locallyIntegrableOn (hw j).locallyIntegrableOn ψ (direction j)
  have hip (j : ι) :
      (∫ x, φ x * db j x) = -(∫ x, fderiv ℝ φ x (direction j) * b j x) := by
    have h := (hw j).integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hl (x : E) : lineDeriv ℝ φ x (direction j) = fderiv ℝ φ x (direction j) :=
      (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv
    have hψ : (ψ : E → ℝ) = φ := TestFunction.coe_mk
    rw [← neg_eq_iff_eq_neg]
    simpa only [hψ, hl, smul_eq_mul] using h.symm
  have hb : ∀ᵐ x ∂(volume : Measure E),
      ∀ j, b j x = (chartBesselPointEvalL hs' h₁ x (u j)).re := by
    rw [ae_all_iff]
    intro j
    filter_upwards [ae_chartBesselContinuousRep hs' h₁ (u j)] with x hx
    exact congrArg Complex.re hx
  have hcut : (fun x => ∑ j, fderiv ℝ φ x (direction j) * b j x) =ᵐ[volume]
      (fun x => ∑ j, fderiv ℝ φ x (direction j) * flux j x) := by
    filter_upwards [hb] with x hx
    by_cases hxΩ : x ∈ Ω
    · apply Finset.sum_congr rfl
      intro j _
      rw [hx j, hFlux j x hxΩ]
    · have hzero := fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h => hxΩ (hφΩ h))
      simp only [hzero, zero_apply, zero_mul]
  have hleftRestrict : (∫ x in Ω, φ x * q x) = ∫ x, φ x * q x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφΩ h)), zero_mul]
  have hrightRestrict : (∫ x in Ω, ∑ j, fderiv ℝ φ x (direction j) * flux j x) =
      ∫ x, ∑ j, fderiv ℝ φ x (direction j) * flux j x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hzero := fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h => hx (hφΩ h))
    simp only [hzero, zero_apply, zero_mul, Finset.sum_const_zero]
  change (∫ x in Ω, φ x * q x) = _
  rw [hleftRestrict, hrightRestrict, ← integral_congr_ae hcut]
  calc
    (∫ x, φ x * q x) = ∫ x, ∑ j, φ x * db j x := by
      apply integral_congr_ae
      filter_upwards [hq] with x hx
      rw [hx, Finset.mul_sum]
    _ = ∑ j, ∫ x, φ x * db j x := integral_finsetSum _ (fun i _ => hleft i)
    _ = -(∑ j, ∫ x, fderiv ℝ φ x (direction j) * b j x) := by
      simp only [hip, Finset.sum_neg_distrib]
    _ = -(∫ x, ∑ j, fderiv ℝ φ x (direction j) * b j x) := by
      rw [integral_finsetSum _ (fun j _ => hright j)]

/-- At orders admitting pointwise evaluation, the same adjoint formula holds
for the continuous representative of the Sobolev divergence. -/
theorem integral_mul_chartBesselPointEvalL_divergence_eq_neg_sum_of_tsupport_subset
    (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    (hs' : finrank ℝ E < 2 * (s + 1)) (h₁ : 0 ≤ s + 1)
    (direction : ι → E) (u : ι → H^{s + 1}(E))
    {Ω : Set E} {flux : ι → E → ℝ}
    (hFlux : ∀ j x, x ∈ Ω → (chartBesselPointEvalL hs' h₁ x (u j)).re = flux j x)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    (∫ x in Ω, φ x * (chartBesselPointEvalL hs h₀ x (chartBesselDivergenceCLM direction u)).re) =
      -(∫ x in Ω, ∑ j, fderiv ℝ φ x (direction j) * flux j x) := by
  rw [← integral_mul_chartBesselDivergence_eq_neg_sum_of_tsupport_subset
    h₀ hs' h₁ direction u hFlux hφ hφc hφΩ]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_chartBesselContinuousRep hs h₀
    (chartBesselDivergenceCLM direction u))] with x hx
  exact congrArg (fun z : ℂ => φ x * z.re) hx.symm

end
end Schauder.Analyticity
